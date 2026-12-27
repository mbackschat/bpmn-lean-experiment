/**
 * Scan-cost probe of the branch `probe/scan-cost`, which is never merged (repository rule 3). It measures how long one
 * Message publication with a correlation criterion takes in the hosted population while `PROBE_INSTANCES` instances wait
 * for a Message of that name and exactly one of them matches, with the Worker's Workflow cache at `PROBE_CACHE` entries.
 * Only the scan as it stands is measured. It starts a Temporal server, so it refuses to run outside GitHub Actions.
 *
 * No product file changes. The product fixes its Worker options in `createHostWorker` and takes no cache size, so the
 * probe wraps `Worker.create` and adds `maxCachedWorkflows` and two interceptors that only observe: one records each
 * Activity attempt, one each Query an Activity makes. No timeout, option or bound of the product changes.
 *
 * Clocks: the server, the Worker and this client are one machine, so the server's event times and `Date.now()` compare.
 *
 * Exit 1 says the measurement failed (the instances did not all come to wait, a publication resolved otherwise than
 * expected, or the cache did not do what the cell names), never that something was slow: a publication that does not
 * answer within its deadline is a result, printed with what the ingress then held.
 */
import { AsyncLocalStorage } from "node:async_hooks";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { availableParallelism, totalmem } from "node:os";
import { fileURLToPath } from "node:url";
import { getHeapStatistics } from "node:v8";

import { kernelProfileOptions, readKernelProgram } from "../packages/bpmn-source/dist/index.js";
import {
  PopulationClient, ProcessClient, Scheduling, processInstanceWorkflowId, type JsonValue,
} from "../packages/temporal-host/dist/client.js";
import {
  keyedLookup, populationIngressWorkflowId, registryShardWorkflowId,
} from "../packages/temporal-host/dist/population-address.js";
import { registryCapacity } from "../packages/temporal-host/dist/population-registry.js";
import { populationMessageQuery, registryLookupQuery } from "../packages/temporal-host/dist/protocol.js";
import { createCachedLocalEnvironment } from "../packages/temporal-host/dist/testing.js";
import { EffectResultKind, createHostWorker } from "../packages/temporal-host/dist/worker.js";

type WorkerSdk = typeof import("../packages/temporal-host/node_modules/@temporalio/worker/lib/index.js");
type ClientSdk = typeof import("../packages/temporal-host/node_modules/@temporalio/client/lib/index.js");
type WorkerOptions = Parameters<WorkerSdk["Worker"]["create"]>[0];

if (process.env["GITHUB_ACTIONS"] !== "true") {
  console.error("this probe starts a Temporal server: it runs on a GitHub-hosted runner only");
  process.exit(64);
}

const hostRequire = createRequire(new URL("../packages/temporal-host/package.json", import.meta.url));
const { Runtime, Worker } = hostRequire("@temporalio/worker") as WorkerSdk;
const { WorkflowNotFoundError } = hostRequire("@temporalio/client") as ClientSdk;

function positive(name: string): number {
  const value = Number(process.env[name]);
  if (!Number.isSafeInteger(value) || value < 1) throw new TypeError(`${name} must be a positive integer`);
  return value;
}

const instances = positive("PROBE_INSTANCES");
const cache = positive("PROBE_CACHE");
/** The ingress takes ten unfinished Updates; each start under way holds at most one of them, its registration. */
const setupConcurrency = 8;
const setupFailureCap = 50;
const setupDeadlineMs = 12 * 60_000;
const publicationDeadlineMs = 4 * 60_000;
const cellDeadlineMs = 20 * 60_000;
const matching = 5;
const unmatching = 3;
/** The product's own bound on one scan Activity attempt (`population-ingress.ts`), read here only to label attempts. */
const scanStartToCloseMs = 60_000;
const metricsAddress = "127.0.0.1:9475";
const messageName = "order-confirmed";
const config = { scheduling: Scheduling.Durable, effectStartToCloseMs: 10_000, historyEventBudget: null };
const root = new URL("../", import.meta.url);
const sleep = (milliseconds: number) => new Promise<void>((resolve) => setTimeout(resolve, milliseconds));
const round = (value: number) => Math.round(value * 10) / 10;
const sum = (values: readonly number[]) => values.reduce((total, value) => total + value, 0);
const message = (error: unknown): string => {
  const parts: string[] = [];
  for (let cause: unknown = error; cause instanceof Error && parts.length < 4; cause = cause.cause) {
    parts.push(`${cause.name}: ${cause.message}`);
  }
  return parts.length === 0 ? String(error) : parts.join(" <- ");
};

function spread(values: readonly number[]) {
  if (values.length === 0) return null;
  const sorted = [...values].sort((left, right) => left - right);
  const at = (share: number) => round(sorted[Math.min(sorted.length - 1, Math.floor(share * sorted.length))]!);
  return { mean: round(sum(sorted) / sorted.length), p50: at(0.5), p95: at(0.95), max: round(sorted.at(-1)!) };
}

// Observation: every Activity attempt and every Query an Activity makes, kept in this process.

interface Attempt {
  readonly type: string;
  readonly attempt: number;
  readonly startMs: number;
  endMs: number | null;
  failure: string | null;
}

interface Question {
  /** The Activity attempt that asked, so an attempt left running never counts for a later publication. */
  readonly of: Attempt;
  readonly type: string;
  readonly ms: number;
  readonly failure: string | null;
}

const attempts: Attempt[] = [];
const questions: Question[] = [];
const underway = new AsyncLocalStorage<Attempt>();
let workerAdded: Readonly<Record<string, unknown>> = {};

const createWorker = Worker.create.bind(Worker);
Worker.create = async (options: WorkerOptions) => {
  if (options.maxCachedWorkflows !== undefined || options.interceptors !== undefined) {
    throw new Error("the product's Worker options now name a cache or interceptors: the probe would replace them");
  }
  workerAdded = { maxCachedWorkflows: cache, interceptors: "observing: Activity attempts, Activity Queries" };
  return createWorker({
    ...options,
    maxCachedWorkflows: cache,
    interceptors: {
      activity: [(context) => ({
        inbound: {
          async execute(input, next) {
            const record: Attempt = { type: context.info.activityType, attempt: context.info.attempt, startMs: Date.now(),
              endMs: null, failure: null };
            attempts.push(record);
            try {
              return await underway.run(record, () => next(input));
            } catch (error) {
              record.failure = message(error);
              throw error;
            } finally {
              record.endMs = Date.now();
            }
          },
        },
      })],
      client: {
        workflow: [{
          async query(input, next) {
            const of = underway.getStore();
            const from = performance.now();
            let failure: string | null = null;
            try {
              return await next(input);
            } catch (error) {
              failure = error instanceof Error ? error.name : String(error);
              throw error;
            } finally {
              if (of !== undefined) questions.push({ of, type: input.queryType, ms: performance.now() - from, failure });
            }
          },
        }],
      },
    },
  });
};

/** The SDK core's cache counters, summed over their label sets. */
async function cacheMetrics(): Promise<Readonly<Record<string, number>>> {
  const answered = await fetch(`http://${metricsAddress}/metrics`, { signal: AbortSignal.timeout(10_000) });
  const sums: Record<string, number> = {};
  for (const line of (await answered.text()).split("\n")) {
    const name = /^[a-z_]+/u.exec(line)?.[0];
    if (name === undefined || !/sticky_cache|workflow_task_replay_latency_(count|sum)/u.test(name)) continue;
    sums[name] = (sums[name] ?? 0) + Number(line.slice(line.lastIndexOf(" ") + 1));
  }
  return sums;
}

function counted(metrics: Readonly<Record<string, number>>, part: string): number {
  return sum(Object.entries(metrics).filter(([name]) => name.includes(part)).map(([, value]) => value));
}

function cacheDelta(before: Readonly<Record<string, number>>, after: Readonly<Record<string, number>>) {
  const delta = (part: string) => counted(after, part) - counted(before, part);
  return {
    replays: delta("workflow_task_replay_latency_count"),
    replayMs: round(delta("workflow_task_replay_latency_sum")),
    stickyMisses: delta("sticky_cache_miss"),
    stickyHits: delta("sticky_cache_hit"),
    forcedEvictions: delta("forced_eviction"),
  };
}

// The stack, as the hosted Temporal tests start it.

const name = `scan-cost-${String(instances)}-${String(cache)}`;
const taskQueue = `bpmn-lean-probe-${name}`;
let environment!: Awaited<ReturnType<typeof createCachedLocalEnvironment>>;
let worker!: Awaited<ReturnType<typeof createHostWorker>>;
let running: Promise<void> | undefined;
let processes: ProcessClient;
let population: PopulationClient;
let program: JsonValue;
let deploymentId = 0;

async function readOrderProgram(): Promise<Readonly<{ program: JsonValue; digest: string }>> {
  const profileId = "cibseven-2.2.0";
  const bytes = await readFile(new URL("scenarios/open-rows/message-correlation-criteria/order-confirmation.bpmn", root));
  const profile = JSON.parse(await readFile(new URL(`profiles/${profileId}/profile.json`, root), "utf8")) as
    Readonly<{ bpmn?: Readonly<{ relationships?: ReadonlyArray<string> }> }>;
  const digest = createHash("sha256").update(bytes).digest("hex");
  const read = await readKernelProgram(
    { bytes, expectedSha256: digest, overlay: null, profile: profileId, limits: { maxBytes: 1024 * 1024, parserDeadlineMs: 1_000 } },
    kernelProfileOptions(profile.bpmn?.relationships ?? []));
  if (read.kind === "refused") throw new Error(`the kernel reader refused the model: ${read.code}`);
  return { program: JSON.parse(JSON.stringify(read.program)) as JsonValue, digest };
}

interface Instance {
  readonly id: string;
  readonly orderId: string;
}

let started = 0;
/** Returns once the chain's start committed and its wait is registered: the start's barrier. */
async function startInstance(): Promise<Instance> {
  const ordinal = started++;
  const instance = { id: `probe-${String(ordinal)}`, orderId: `O-${String(ordinal)}` };
  const result = await processes.start({
    workflowId: processInstanceWorkflowId(name, instance.id), program, config,
    start: { kind: "start", commandId: `start-${instance.id}`, instanceId: instance.id,
      variables: [{ name: "orderId", value: { kind: "string", value: instance.orderId } }] },
    population: { population: name, deploymentId },
  });
  if (result.outcome !== "committed") throw new Error(`start of ${instance.id}: ${result.outcome} ${String(result.code)}`);
  return instance;
}

const ingressHandle = (runId?: string) => environment.client.workflow.getHandle(populationIngressWorkflowId(name), runId);

async function ingressState(runId?: string) {
  const described = await ingressHandle(runId).describe();
  return { runId: described.runId, events: described.historyLength, bytes: described.historySize ?? 0,
    pending: described.raw.pendingActivities ?? [] };
}

async function quiet(deadlineMs: number): Promise<void> {
  const stop = Date.now() + deadlineMs;
  while (await population.backlog() > 0 || (await ingressState()).pending.length > 0) {
    if (Date.now() > stop) throw new Error("the ingress did not come to rest");
    await sleep(200);
  }
}

/** The chains the registry shards hold under the Message's name, and the shards that ever started. */
async function registeredWaits(): Promise<Readonly<{ chains: number; shards: number }>> {
  const lookup = keyedLookup({ kind: "message", name: messageName, channel: null, deployments: null });
  let chains = 0;
  let shards = 0;
  for (let shard = 0; shard < registryCapacity.shards; shard += 1) {
    const handle = environment.client.workflow.getHandle(registryShardWorkflowId(name, shard));
    let after: string | null = null;
    try {
      for (let more = true; more;) {
        const page: Readonly<{ chains: readonly string[]; more: boolean }> =
          await handle.query(registryLookupQuery, lookup, after);
        chains += page.chains.length;
        after = page.chains.at(-1) ?? after;
        more = page.more;
      }
      shards += 1;
    } catch (error) {
      if (!(error instanceof WorkflowNotFoundError)) throw error;
    }
  }
  return { chains, shards };
}

// History of the ingress: what one publication added, and where its time went on the server's clock.

type History = Awaited<ReturnType<ReturnType<typeof ingressHandle>["fetchHistory"]>>;
type Event = NonNullable<History["events"]>[number];

const id = (value: unknown): number => Number(String(value));
const eventMs = (event: Event): number => id(event.eventTime?.seconds) * 1_000 + (event.eventTime?.nanos ?? 0) / 1e6;

/** The ingress's events added by one publication, one list for each Run they fell in. */
function analyse(runs: readonly (readonly Event[])[]) {
  const activities = new Map<number, { type: string; scheduledMs: number; startedMs: number | null; endMs: number | null;
    attempt: number; lastFailure: string | null; resultBytes: number }>();
  const tasks = new Map<number, { scheduledMs: number; startedMs: number | null; endMs: number | null }>();
  const updates = new Map<number, { name: string; acceptedMs: number; completedMs: number | null }>();
  for (const [run, events] of runs.entries()) {
    // Event identifiers start again in a new Run.
    const key = (eventId: unknown) => run * 1e9 + id(eventId);
    for (const event of events) {
      const scheduled = event.activityTaskScheduledEventAttributes;
      if (scheduled != null) {
        activities.set(key(event.eventId), { type: scheduled.activityType?.name ?? "?", scheduledMs: eventMs(event),
          startedMs: null, endMs: null, attempt: 0, lastFailure: null, resultBytes: 0 });
      }
      const begun = event.activityTaskStartedEventAttributes;
      const running = begun == null ? undefined : activities.get(key(begun.scheduledEventId));
      if (begun != null && running !== undefined) {
        running.startedMs = eventMs(event);
        running.attempt = begun.attempt ?? 1;
        running.lastFailure = begun.lastFailure?.message ?? null;
      }
      const completed = event.activityTaskCompletedEventAttributes;
      const done = completed == null ? undefined : activities.get(key(completed.scheduledEventId));
      if (completed != null && done !== undefined) {
        done.endMs = eventMs(event);
        done.resultBytes = sum((completed.result?.payloads ?? []).map((payload) => payload.data?.length ?? 0));
      }
      if (event.workflowTaskScheduledEventAttributes != null) {
        tasks.set(key(event.eventId), { scheduledMs: eventMs(event), startedMs: null, endMs: null });
      }
      const taskStarted = event.workflowTaskStartedEventAttributes;
      const task = taskStarted == null ? undefined : tasks.get(key(taskStarted.scheduledEventId));
      if (task !== undefined) task.startedMs = eventMs(event);
      const taskDone = event.workflowTaskCompletedEventAttributes;
      const finished = taskDone == null ? undefined : tasks.get(key(taskDone.scheduledEventId));
      if (finished !== undefined) finished.endMs = eventMs(event);
      const accepted = event.workflowExecutionUpdateAcceptedEventAttributes;
      if (accepted != null) {
        updates.set(key(event.eventId), { name: accepted.acceptedRequest?.input?.name ?? "?", acceptedMs: eventMs(event),
          completedMs: null });
      }
      const answered = event.workflowExecutionUpdateCompletedEventAttributes;
      const update = answered == null ? undefined : updates.get(key(answered.acceptedEventId));
      if (update !== undefined) update.completedMs = eventMs(event);
    }
  }
  const byType = (type: string) => [...activities.values()].filter((activity) => activity.type === type);
  const queueMs = (type: string) => round(sum(byType(type).map((a) => (a.startedMs ?? a.scheduledMs) - a.scheduledMs)));
  const runMs = (type: string) => round(sum(byType(type).map((a) => a.endMs === null ? 0 : a.endMs - (a.startedMs ?? a.scheduledMs))));
  const complete = [...tasks.values()].filter((task) => task.startedMs !== null && task.endMs !== null);
  return {
    command: [...updates.values()].find((update) => update.name === "command") ?? null,
    scan: {
      activities: byType("scanPopulation").length,
      queueMs: queueMs("scanPopulation"),
      runMs: runMs("scanPopulation"),
      resultBytes: sum(byType("scanPopulation").map((a) => a.resultBytes)),
      recordedAttempt: Math.max(0, ...byType("scanPopulation").map((a) => a.attempt)),
      lastFailure: byType("scanPopulation").map((a) => a.lastFailure).find((failure) => failure !== null) ?? null,
    },
    deliver: { queueMs: queueMs("deliverPopulation"), runMs: runMs("deliverPopulation") },
    deregister: { activities: byType("registerInShard").length, runMs: runMs("registerInShard") },
    ingressTasks: {
      count: complete.length,
      queueMs: round(sum(complete.map((task) => task.startedMs! - task.scheduledMs))),
      runMs: round(sum(complete.map((task) => task.endMs! - task.startedMs!))),
      longestRunMs: round(Math.max(0, ...complete.map((task) => task.endMs! - task.startedMs!))),
    },
    updates: [...updates.values()].map((update) => update.name),
  };
}

/** The events the ingress recorded after `before`, across a Continue-As-New, and what they added. */
async function growth(before: Readonly<{ runId: string; events: number; bytes: number }>) {
  const now = await ingressState();
  const rolledOver = now.runId !== before.runId;
  const old = rolledOver ? await ingressState(before.runId) : now;
  const runs: Event[][] = [((await ingressHandle(before.runId).fetchHistory()).events ?? []).slice(before.events)];
  if (rolledOver) runs.push((await ingressHandle(now.runId).fetchHistory()).events ?? []);
  return {
    analysis: analyse(runs),
    events: old.events - before.events + (rolledOver ? now.events : 0),
    bytes: old.bytes - before.bytes + (rolledOver ? now.bytes : 0),
    rolledOver,
  };
}

// One publication.

let publications = 0;
const scansRunning = () => attempts.filter((attempt) => attempt.type === "scanPopulation" && attempt.endMs === null);

async function publish(target: Instance | null, warmup: boolean) {
  const ordinal = ++publications;
  const commandId = `publish-${String(ordinal)}`;
  const orderId = target === null ? `none-${String(ordinal)}` : target.orderId;
  const command = {
    commandId, address: { name: messageName },
    criteria: [{ target: { kind: "processVariable", name: "orderId" }, expected: { kind: "string", value: orderId } }],
    variables: [], mode: "executionsOnly",
  };
  const before = await ingressState();
  const metricsBefore = await cacheMetrics();
  const attemptsFrom = attempts.length;
  const questionsFrom = questions.length;
  const followsRunningScan = scansRunning().length > 0;
  const sentAtMs = Date.now();
  const sent = performance.now();
  let notTaken = 0;
  let pendingReads = 0;
  let pollSleepMs = 0;

  const answerOf = async () => {
    let outcome: Awaited<ReturnType<PopulationClient["submit"]>>;
    for (;;) {
      try {
        outcome = await population.submit("publish", command);
        break;
      } catch (error) {
        // The ingress is ending a Run: the client the product ships asks again, and so does this one.
        if (!(error instanceof Error) || error.name !== "NotTakenError" || notTaken >= 15) throw error;
        notTaken += 1;
        pollSleepMs += 200;
        await sleep(200);
      }
    }
    if ("refused" in outcome) throw new Error(`the publication was refused: ${outcome.refused}`);
    if (outcome.kind === "answered") return outcome.answer;
    for (let pauseMs = 200; ; pauseMs = Math.min(5_000, pauseMs * 1.5)) {
      pendingReads += 1;
      const answer = await population.answered("publish", command, pendingReads);
      if (answer !== null) return answer;
      pollSleepMs += pauseMs;
      await sleep(pauseMs);
    }
  };

  let expired: NodeJS.Timeout | undefined;
  const answer = await Promise.race([
    answerOf(),
    new Promise<null>((resolve) => { expired = setTimeout(() => resolve(null), publicationDeadlineMs); }),
  ]);
  clearTimeout(expired);
  const wallMs = round(performance.now() - sent);
  const returnedAtMs = Date.now();
  // Read before any Query of the probe's own, which would add a task and, with a small cache, a replay.
  const metricsAfter = await cacheMetrics();
  const label = { cell: { instances, cache }, ordinal, kind: target === null ? "none" : "match", warmup, followsRunningScan };
  const observed = () => {
    const scans = attempts.slice(attemptsFrom).filter((attempt) => attempt.type === "scanPopulation");
    const asked = questions.slice(questionsFrom).filter((question) => scans.includes(question.of));
    const shardReads = asked.filter((question) => question.type === registryLookupQuery.name);
    const chains = asked.filter((question) => question.type === populationMessageQuery.name);
    return {
      scanAttempts: scans.length,
      scanAttemptMs: scans.map((attempt) => (attempt.endMs ?? Date.now()) - attempt.startMs),
      scanAttemptsStillRunning: scans.filter((attempt) => attempt.endMs === null).length,
      scanAttemptsOverOneMinute: scans.filter((attempt) => (attempt.endMs ?? Date.now()) - attempt.startMs > scanStartToCloseMs).length,
      scanAttemptFailures: scans.map((attempt) => attempt.failure).filter((failure) => failure !== null),
      shardReads: shardReads.length,
      shardReadsNeverStarted: shardReads.filter((question) => question.failure === "WorkflowNotFoundError").length,
      shardReadTotalMs: round(sum(shardReads.map((question) => question.ms))),
      questions: chains.length,
      questionsOfEachAttempt: scans.map((attempt) => chains.filter((question) => question.of === attempt).length),
      questionFailures: chains.filter((question) => question.failure !== null).length,
      questionMs: spread(chains.map((question) => question.ms)),
    };
  };
  const cached = () => ({ ...cacheDelta(metricsBefore, metricsAfter), cachedAfter: worker.getStatus().numCachedWorkflows });

  if (answer === null) {
    const now = await ingressState();
    return {
      ...label, timedOut: true as const, wallMs, ...observed(), cache: cached(),
      ingressPending: now.pending.map((activity) => ({ type: activity.activityType?.name, attempt: activity.attempt,
        lastFailure: activity.lastFailure?.message ?? null })),
    };
  }
  await quiet(60_000);
  const grown = await growth(before);
  const resolution = answer.resolution as Readonly<{ kind: string; target?: Readonly<{ processInstanceId: string }> }>;
  const asExpected = target === null ? resolution.kind === "noMatch"
    : resolution.kind === "committed" && resolution.target?.processInstanceId === target.id;
  const questioned = observed();
  const { command: update, scan, ...server } = grown.analysis;
  return {
    ...label, timedOut: false as const, wallMs, resolution: resolution.kind, asExpected,
    notTaken, pendingReads, pollSleepMs,
    requestToAcceptedMs: update === null ? null : round(update.acceptedMs - sentAtMs),
    ingressMs: update === null || update.completedMs === null ? null : round(update.completedMs - update.acceptedMs),
    completedToReturnMs: update === null || update.completedMs === null ? null : round(returnedAtMs - update.completedMs),
    scan,
    ...questioned,
    // The server records the start of the last attempt only, so `scan.runMs` and this quotient are that attempt's.
    scanMsPerQuestion: (questioned.questionsOfEachAttempt.at(-1) ?? 0) === 0 ? null
      : round(scan.runMs / questioned.questionsOfEachAttempt.at(-1)!),
    scanRunLessShardReadsMs: round(scan.runMs - questioned.shardReadTotalMs),
    ...server,
    events: grown.events, bytes: grown.bytes, rolledOver: grown.rolledOver,
    cache: cached(),
  };
}

type Publication = Awaited<ReturnType<typeof publish>>;
type Answered = Extract<Publication, { timedOut: false }>;

// The cell.

const measured: Publication[] = [];
const failures: string[] = [];
let setup: Record<string, unknown> = {};
let reported = false;

function report(stopped: string | null): number {
  const answered = measured.filter((entry): entry is Answered => !entry.timedOut && !entry.warmup);
  const median = (values: readonly (number | null)[]) => spread(values.filter((value) => value !== null))?.p50 ?? null;
  const summary = Object.fromEntries((["match", "none"] as const).map((kind) => {
    const of = answered.filter((entry) => entry.kind === kind);
    return [kind, {
      publications: of.length,
      wallMs: median(of.map((entry) => entry.wallMs)),
      ingressMs: median(of.map((entry) => entry.ingressMs)),
      scanRunMs: median(of.map((entry) => entry.scan.runMs)),
      shardReadTotalMs: median(of.map((entry) => entry.shardReadTotalMs)),
      questions: median(of.map((entry) => entry.questions)),
      scanMsPerQuestion: median(of.map((entry) => entry.scanMsPerQuestion)),
      deliverRunMs: median(of.map((entry) => entry.deliver.runMs)),
      events: median(of.map((entry) => entry.events)),
      bytes: median(of.map((entry) => entry.bytes)),
      replays: median(of.map((entry) => entry.cache.replays)),
      replayMs: median(of.map((entry) => entry.cache.replayMs)),
    }];
  }));
  const scans = attempts.filter((attempt) => attempt.type === "scanPopulation");
  const timeouts = scans.filter((attempt) => (attempt.endMs ?? Date.now()) - attempt.startMs > scanStartToCloseMs).length;
  console.log(`CELL ${JSON.stringify({ instances, cache, stopped, failures, setup, summary,
    scanAttempts: scans.length, scanAttemptsOverOneMinute: timeouts, publications: measured })}`);
  console.log(`\ninstances=${String(instances)} cache=${String(cache)} (medians of the measured publications are in CELL.summary)`);
  console.log("| # | kind | warm-up | wall ms | ingress ms | scan ms | shard reads ms | questions | ms/question | deliver ms | events | bytes | replays | replay ms | misses | evictions | scan attempts |");
  console.log(`|${"---|".repeat(17)}`);
  for (const entry of measured) {
    const row = entry.timedOut
      ? [entry.ordinal, entry.kind, entry.warmup, `>${String(entry.wallMs)}`, "-", "-", entry.shardReadTotalMs, entry.questions, "-", "-",
        "-", "-", entry.cache.replays, entry.cache.replayMs, entry.cache.stickyMisses, entry.cache.forcedEvictions, entry.scanAttempts]
      : [entry.ordinal, entry.kind, entry.warmup, entry.wallMs, entry.ingressMs, entry.scan.runMs, entry.shardReadTotalMs, entry.questions,
        entry.scanMsPerQuestion, entry.deliver.runMs, entry.events, entry.bytes, entry.cache.replays, entry.cache.replayMs,
        entry.cache.stickyMisses, entry.cache.forcedEvictions, entry.scanAttempts];
    console.log(`| ${row.join(" | ")} |`);
  }
  for (const failure of failures) console.log(`::error title=measurement failed::${failure}`);
  reported = true;
  return failures.length === 0 ? 0 : 1;
}

async function cell(): Promise<void> {
  const heapMiB = getHeapStatistics().heap_size_limit / 1024 / 1024;
  console.log(`MACHINE ${JSON.stringify({ node: process.version, cpus: availableParallelism(),
    memoryMiB: Math.round(totalmem() / 1024 / 1024), heapLimitMiB: Math.round(heapMiB),
    // `addDefaultWorkerOptions` of `@temporalio/worker` 1.27.0, for a reused V8 context.
    sdkDefaultCachedWorkflows: Math.max(Math.floor((Math.max(heapMiB - 200, 0) * 600) / 1024), 10) })}`);
  Runtime.install({ telemetryOptions: { metrics: { prometheus: { bindAddress: metricsAddress } } } });
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-probe-scan-cost", downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", root)),
  });
  worker = await createHostWorker({
    connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000,
    effects: async () => ({ kind: EffectResultKind.Success, outputs: [] }),
  });
  running = worker.run();
  running.catch((error: unknown) => {
    failures.push(`the Worker stopped: ${message(error)}`);
    process.exit(report("the Worker stopped"));
  });
  console.log(`WORKER ${JSON.stringify({ addedToTheProductsOptions: workerAdded })}`);
  processes = new ProcessClient(environment.client, taskQueue);
  population = new PopulationClient(environment.client, taskQueue, name, config);
  const model = await readOrderProgram();
  program = model.program;
  const deployed = await population.registerDeployment({ deploymentRequestId: name, digest: model.digest, program });
  if (!("deploymentId" in deployed)) throw new Error(`deployment refused: ${deployed.refused}`);
  deploymentId = deployed.deploymentId;

  const waiting: Instance[] = [];
  const startFailures: string[] = [];
  const metricsAtStart = await cacheMetrics();
  const setupFrom = performance.now();
  const setupStop = Date.now() + setupDeadlineMs;
  const every = Math.max(1, Math.floor(instances / 10));
  let claimed = 0;
  await Promise.all(Array.from({ length: Math.min(setupConcurrency, instances) }, async () => {
    while (claimed < instances && startFailures.length < setupFailureCap && Date.now() < setupStop) {
      claimed += 1;
      try {
        waiting.push(await startInstance());
        if (waiting.length % every === 0) {
          const seconds = (performance.now() - setupFrom) / 1_000;
          console.log(`SETUP ${String(waiting.length)}/${String(instances)} waiting after ${String(round(seconds))} s, ${String(startFailures.length)} failures`);
        }
      } catch (error) {
        claimed -= 1;
        startFailures.push(message(error));
        if (startFailures.length <= 5) console.log(`SETUP failure: ${message(error)}`);
      }
    }
  }));
  const setupSeconds = (performance.now() - setupFrom) / 1_000;
  const registrations = attempts.filter((attempt) => attempt.type === "registerPopulation");
  const metricsAfterSetup = await cacheMetrics();
  setup = {
    waiting: waiting.length, seconds: round(setupSeconds), instancesPerSecond: round(waiting.length / setupSeconds),
    concurrency: setupConcurrency, startFailures: startFailures.length, firstStartFailures: startFailures.slice(0, 5),
    registrationRetries: registrations.filter((attempt) => attempt.attempt > 1).length,
    cache: cacheDelta(metricsAtStart, metricsAfterSetup), cachedWorkflows: worker.getStatus().numCachedWorkflows,
    rssMiB: Math.round(process.memoryUsage().rss / 1024 / 1024),
  };
  if (waiting.length !== instances) failures.push(`only ${String(waiting.length)} of ${String(instances)} instances wait`);
  await quiet(120_000);
  const registry = await registeredWaits();
  const ingress = await ingressState();
  setup = { ...setup, registeredWaits: registry.chains, registryShards: registry.shards,
    ingressRunEvents: ingress.events, ingressRunBytes: ingress.bytes };
  console.log(`SETUP ${JSON.stringify(setup)}`);
  console.log(`METRICS ${JSON.stringify(await cacheMetrics())}`);
  // A start that failed may still have left its chain waiting; anything else unexplained says the count is not the cell's.
  if (registry.chains < waiting.length || registry.chains > waiting.length + startFailures.length) {
    failures.push(`the registry holds ${String(registry.chains)} waits for ${String(waiting.length)} waiting instances`);
  }
  if (waiting.length === 0) return;
  const exceeded = waiting.length + registry.shards > cache;
  if (!exceeded && worker.getStatus().numCachedWorkflows < waiting.length) {
    failures.push("the cache meant to hold every Workflow holds fewer than the waiting instances");
  }
  await sleep(5_000);

  const plan = [
    { match: true, warmup: true }, { match: false, warmup: true },
    ...Array.from({ length: matching }, () => ({ match: true, warmup: false })),
    ...Array.from({ length: unmatching }, () => ({ match: false, warmup: false })),
  ];
  let matches = 0;
  for (const step of plan) {
    let target: Instance | null = null;
    if (step.match) {
      const at = Math.floor((((matches % matching) + 0.5) / matching) * waiting.length);
      target = waiting.splice(at, 1)[0]!;
      matches += 1;
    }
    const entry = await publish(target, step.warmup);
    measured.push(entry);
    console.log(`PUB ${JSON.stringify(entry)}`);
    // The ingress runs one command at a time: one that did not answer still holds it.
    if (entry.timedOut) break;
    if (!entry.asExpected) failures.push(`publication ${String(entry.ordinal)} resolved ${entry.resolution}`);
    // Another instance takes the place of the one served, so the same number waits at every publication.
    if (target !== null) {
      waiting.push(await startInstance());
      await quiet(60_000);
    }
    // An attempt the server gave up goes on asking; the next publication would share the Worker with it.
    for (const stop = Date.now() + 2 * scanStartToCloseMs; scansRunning().length > 0 && Date.now() < stop;) await sleep(500);
  }
  const counted = measured.filter((entry) => !entry.warmup);
  const misses = sum(counted.map((entry) => entry.cache.replays + entry.cache.stickyMisses));
  setup = { ...setup, cacheExceeded: exceeded, replaysAndMissesInMeasuredPublications: misses };
  // With the Workflows outnumbering the cache, publications that replay nothing would say nothing of a small cache.
  if (exceeded && counted.length > 0 && misses === 0) failures.push("the cache was to be exceeded, and nothing was replayed");
}

const deadline = setTimeout(() => {
  if (measured.length === 0) failures.push("the cell's deadline passed before any publication was measured");
  process.exit(reported ? (failures.length === 0 ? 0 : 1) : report("the cell's deadline passed"));
}, cellDeadlineMs);

let status: number;
try {
  await cell();
  status = report(null);
} catch (error) {
  console.error(error);
  failures.push(message(error));
  status = report("the probe failed");
}
clearTimeout(deadline);
// An Activity of an unanswered publication may still run; its Worker is told to stop and the process ends either way.
try {
  worker?.shutdown();
  await Promise.race([running?.then(() => environment.teardown()), sleep(30_000)]);
} catch (error) {
  console.log(`teardown: ${message(error)}`);
}
process.exit(status);
