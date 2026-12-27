/**
 * Measurement of the branch `probe/scan-cost-2`, which is never merged (repository rule 3): what one correlated Message
 * publication costs in the shape Product 2 sends it (one deployment, an operation channel, one modeled key as the
 * criterion, executions only) while many instances wait on that channel, read in three ways on one population:
 *
 * - `today`: the product's scan, one registry shard after another, every chain found asked;
 * - `parallel`: only the shards the ingress counts as holding somebody, 32 at a time, then every chain found, 32 at a time;
 * - `filter`: as `parallel`, but a shard names only the chains whose registered key value does not exclude them.
 *
 * It starts a Temporal server, so it refuses to run outside GitHub Actions. `PROBE_JOB` names one entry of `jobs`. It
 * prints MACHINE, SETUP, one PUB line for each publication, one CELL line for each phase and a last JOB line; the
 * file under `probe-results/` holds the same and every question's time.
 *
 * Clocks: server, Worker and client are one machine, so an Activity's scheduled time, which the server gives, and
 * `Date.now()` compare. A chain's commit is read as the scheduled time of the registration Activity that the same
 * Workflow Task ordered.
 *
 * Exit 1 says the measurement failed (a phase threw, instances are missing, a publication resolved otherwise than
 * expected), never that something was slow.
 */
import { AsyncLocalStorage } from "node:async_hooks";
import { createHash } from "node:crypto";
import { appendFileSync, mkdirSync } from "node:fs";
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { availableParallelism, totalmem } from "node:os";
import { monitorEventLoopDelay } from "node:perf_hooks";
import { fileURLToPath } from "node:url";
import { getHeapStatistics } from "node:v8";

import { kernelProfileOptions, readKernelProgram } from "../packages/bpmn-source/dist/index.js";
import {
  PopulationClient, ProcessClient, Scheduling, processInstanceWorkflowId, type JsonValue,
} from "../packages/temporal-host/dist/client.js";
import { messageScan, type MessageScanVariant } from "../packages/temporal-host/dist/population-activities.js";
import {
  addressKey, correlationKeyDigest, populationIngressWorkflowId, registryShardWorkflowId,
} from "../packages/temporal-host/dist/population-address.js";
import { registryCapacity } from "../packages/temporal-host/dist/population-registry.js";
import { populationMessageQuery, registryLookupQuery } from "../packages/temporal-host/dist/protocol.js";
import { temporalCliVersion } from "../packages/temporal-host/dist/testing.js";
import { EffectResultKind, createHostWorker } from "../packages/temporal-host/dist/worker.js";

type WorkerSdk = typeof import("../packages/temporal-host/node_modules/@temporalio/worker/lib/index.js");
type TestingSdk = typeof import("../packages/temporal-host/node_modules/@temporalio/testing/lib/index.js");
type WorkerOptions = Parameters<WorkerSdk["Worker"]["create"]>[0];

if (process.env["GITHUB_ACTIONS"] !== "true") {
  console.error("this probe starts a Temporal server: it runs on a GitHub-hosted runner only");
  process.exit(64);
}

// What each job does.

type Reading = "today" | "parallel" | "filter" | "filter1" | "filter8" | "filter256" | "parallel128";
const readings: Readonly<Record<Reading, MessageScanVariant | null>> = {
  today: null,
  parallel: { filter: false, shardsAtOnce: 32, questionsAtOnce: 32 },
  parallel128: { filter: false, shardsAtOnce: 128, questionsAtOnce: 128 },
  filter: { filter: true, shardsAtOnce: 32, questionsAtOnce: 32 },
  filter1: { filter: true, shardsAtOnce: 1, questionsAtOnce: 1 },
  filter8: { filter: true, shardsAtOnce: 8, questionsAtOnce: 8 },
  filter256: { filter: true, shardsAtOnce: 256, questionsAtOnce: 256 },
};

/** A match ends its instance, a miss finds nobody, `hot` carries the value many instances wait with. */
type Kind = "match" | "miss" | "hot";
type Phase =
  /** Rounds of every reading and kind in turn, idle, until `rounds` or `minutes` are used. */
  | { readonly do: "compare"; readonly label: string; readonly readings: readonly Reading[]; readonly kinds: readonly Kind[];
      readonly rounds: number; readonly minutes: number; readonly deadlineMs?: number; readonly expect?: "unsupported" }
  /** Misses one after another without a pause: what the server sustains. */
  | { readonly do: "series"; readonly reading: Reading; readonly count: number; readonly minutes: number }
  /** Key changes and inputs that change no key, one at a time on an idle system. */
  | { readonly do: "commits"; readonly count: number; readonly minutes: number }
  /** Publications one after another while keys change and instances open at a fixed rate a second. */
  | { readonly do: "load"; readonly changes: number; readonly openings: number; readonly seconds: number; readonly readings: readonly Reading[] }
  /** One instance changes its value while publications for the old and the new value run. */
  | { readonly do: "race"; readonly readings: readonly Reading[]; readonly rounds: number; readonly minutes: number }
  /** More instances: with one shared value, with no value, or with one of a type no publication carries. */
  | { readonly do: "open"; readonly count: number; readonly as: Waiting };
type Waiting = "own" | "hot" | "unset" | "invalid";

interface Job {
  readonly waiting: number;
  readonly cache: number;
  readonly inputs: number;
  /** `hot`: every instance but ten waits with one value; `unset`: one in a hundred has none. */
  readonly keys?: "hot" | "unset";
  /** Lifts the server's default limits of requests a second: at its matching service alone, or at every service. */
  readonly raisedLimits?: readonly string[];
  readonly workflowThreads?: number;
  readonly phases: readonly Phase[];
}

const three = ["today", "parallel", "filter"] as const;
const both = ["match", "miss"] as const;
const many = 12_000;
const compared = (rounds: number, minutes: number): Phase =>
  ({ do: "compare", label: "readings", readings: three, kinds: both, rounds, minutes });
const filtered = (rounds: number): Phase =>
  ({ do: "compare", label: "filter alone", readings: ["filter"], kinds: ["match"], rounds, minutes: 4 });
const load = (changes: number, openings: number): Phase =>
  ({ do: "load", changes, openings, seconds: 75, readings: ["filter", "parallel", "today"] });
/** The population's bound is 8,192 registrations; an instance that takes another's place needs one free. */
const full = 8_180;

const jobs: Readonly<Record<string, Job>> = {
  "1-large": { waiting: 1, cache: many, inputs: 10, phases: [compared(20, 8), { do: "commits", count: 40, minutes: 3 }, filtered(40)] },
  "300-large": { waiting: 300, cache: many, inputs: 10,
    phases: [compared(20, 9), filtered(50), { do: "commits", count: 40, minutes: 3 }, { do: "series", reading: "filter", count: 60, minutes: 2 },
      { do: "race", readings: ["filter", "parallel"], rounds: 30, minutes: 6 }] },
  "300-small-10": { waiting: 300, cache: 50, inputs: 10, phases: [compared(15, 14), filtered(40), { do: "commits", count: 40, minutes: 3 }] },
  "300-small-100": { waiting: 300, cache: 50, inputs: 100, phases: [compared(10, 14), filtered(30)] },
  "300-small-500": { waiting: 300, cache: 50, inputs: 500, phases: [filtered(20), { ...compared(6, 10), deadlineMs: 150_000 } as Phase] },
  "3000-large": { waiting: 3_000, cache: many, inputs: 10,
    phases: [compared(10, 10), filtered(50), { do: "commits", count: 40, minutes: 3 },
      { do: "compare", label: "how many at once", readings: ["filter1", "filter8", "filter", "filter256", "parallel128"], kinds: ["match"], rounds: 10, minutes: 6 },
      { do: "series", reading: "filter", count: 60, minutes: 2 }] },
  "3000-large-raised": { waiting: 3_000, cache: many, inputs: 10, raisedLimits: ["matching.rps"],
    phases: [compared(10, 10), { do: "compare", label: "how many at once", readings: ["filter", "filter256", "parallel128"], kinds: ["match"], rounds: 10, minutes: 5 },
      { do: "series", reading: "filter", count: 60, minutes: 2 }] },
  "3000-small": { waiting: 3_000, cache: 50, inputs: 10, phases: [filtered(30), { ...compared(5, 15), deadlineMs: 150_000 } as Phase] },
  "3000-hot": { waiting: 3_000, cache: many, inputs: 10, keys: "hot",
    phases: [{ do: "compare", label: "one value for nearly all", readings: three, kinds: ["hot", "match", "miss"], rounds: 8, minutes: 14 }] },
  "3000-unset": { waiting: 3_000, cache: many, inputs: 10, keys: "unset",
    phases: [{ do: "compare", label: "one in a hundred unset", readings: three, kinds: both, rounds: 7, minutes: 9, expect: "unsupported" },
      { do: "open", count: 30, as: "invalid" },
      { do: "compare", label: "unset and wrongly typed", readings: three, kinds: ["match"], rounds: 7, minutes: 6, expect: "unsupported" }] },
  "3000-changes": { waiting: 3_000, cache: many, inputs: 10, phases: [load(0, 0), load(1, 0), load(10, 0)] },
  "3000-openings": { waiting: 3_000, cache: many, inputs: 10, phases: [load(0, 1), load(0, 10)] },
  "3000-both": { waiting: 3_000, cache: many, inputs: 10, phases: [load(1, 1), load(10, 10)] },
  "3000-small-changes": { waiting: 3_000, cache: 50, inputs: 10,
    phases: [{ do: "commits", count: 40, minutes: 3 }, { do: "load", changes: 1, openings: 1, seconds: 120, readings: ["filter", "parallel"] },
      { do: "load", changes: 10, openings: 0, seconds: 120, readings: ["filter"] }] },
  "3000-race": { waiting: 3_000, cache: many, inputs: 10, phases: [{ do: "race", readings: ["filter", "parallel"], rounds: 40, minutes: 20 }] },
  "8192-large": { waiting: full, cache: many, inputs: 10, workflowThreads: 2,
    phases: [filtered(30), { ...compared(5, 12), deadlineMs: 150_000 } as Phase, { do: "commits", count: 30, minutes: 2 }] },
  "8192-large-raised": { waiting: full, cache: many, inputs: 10, workflowThreads: 2, raisedLimits: ["matching.rps", "history.rps", "frontend.rps", "frontend.namespaceRPS"],
    phases: [filtered(20), { ...compared(5, 12), deadlineMs: 150_000 } as Phase] },
  "8192-small": { waiting: full, cache: 50, inputs: 10, phases: [filtered(20), { ...compared(2, 14), deadlineMs: 130_000 } as Phase] },
};

const jobName = process.env["PROBE_JOB"] ?? "";
const job = jobs[jobName]!;
if (job === undefined) throw new TypeError(`PROBE_JOB names no job: ${jobName}`);

const root = new URL("../", import.meta.url);
const jobDeadlineMs = 39 * 60_000;
const setupDeadlineMs = 17 * 60_000;
/** The ingress holds ten unfinished Updates; each start under way holds at most one of them, its registration. */
const startsAtOnce = 8;
/** Lanes that each open an instance and give it its inputs one after another, so a small cache still holds it. */
const lanes = 24;
/** Long enough for the server's budget of requests to fill up again between two publications. */
const pauseMs = 2_500;
/** From here on a question is written down by itself: two hundred times the usual one, half the pause looked for. */
const slowMs = 400;
const workerMetrics = "127.0.0.1:9475";
const serverMetricsPort = 9_476;
const keyName = "CorrelationKey_SettlementReference";
const hotValue = "hot";
const channel = (operation: string, message: string) =>
  ({ kind: "operationMessage", interfaceId: "Interface_ClearingHouse", interfaceOperationId: operation, messageId: message });
const correlated = channel("Operation_ConfirmSettlement", "Message_SettlementConfirmed");
const changing = channel("Operation_ChangeReference", "Message_ReferenceChanged");
const correlatedKey = addressKey({ message: { channel: correlated } }).message!.channel;
const config = { scheduling: Scheduling.Durable, effectStartToCloseMs: 10_000, historyEventBudget: null };

const hostRequire = createRequire(new URL("../packages/temporal-host/package.json", import.meta.url));
const { Runtime, Worker } = hostRequire("@temporalio/worker") as WorkerSdk;
const { TestWorkflowEnvironment } = hostRequire("@temporalio/testing") as TestingSdk;

const sleep = (ms: number) => new Promise<void>((resolve) => setTimeout(resolve, ms));
const round = (value: number) => Math.round(value * 10) / 10;
const sum = (values: readonly number[]) => values.reduce((total, value) => total + value, 0);
const message = (error: unknown): string => {
  const parts: string[] = [];
  for (let cause: unknown = error; cause instanceof Error && parts.length < 4; cause = cause.cause) parts.push(`${cause.name}: ${cause.message}`);
  return parts.length === 0 ? String(error) : parts.join(" <- ");
};

function spread(values: readonly number[]) {
  if (values.length === 0) return null;
  const sorted = [...values].sort((left, right) => left - right);
  const at = (share: number) => round(sorted[Math.min(sorted.length - 1, Math.ceil(share * sorted.length) - 1)]!);
  return { n: sorted.length, min: round(sorted[0]!), p50: at(0.5), p95: at(0.95), p99: at(0.99), max: round(sorted.at(-1)!) };
}
const spreadAll = (values: readonly number[]) => values.length === 0 ? null : { ...spread(values), all: values.map(round) };

const resultsFile = fileURLToPath(new URL(`probe-results/${jobName}.jsonl`, root));
mkdirSync(fileURLToPath(new URL("probe-results/", root)), { recursive: true });
/** One line on the log and in the file, which also takes `more`. */
function put(tag: string, value: object, more: object = {}): void {
  console.log(`${tag} ${JSON.stringify({ job: jobName, ...value })}`);
  appendFileSync(resultsFile, `${JSON.stringify({ tag, job: jobName, ...value, ...more })}\n`);
}

// Observation: every Activity attempt, every Query an Activity makes, and what the server refused.

interface Attempt {
  readonly type: string;
  readonly attempt: number;
  /** When the Workflow Task that ordered it completed, on the server's clock. */
  readonly scheduledMs: number;
  readonly startMs: number;
  endMs: number | null;
  failure: string | null;
  readonly registration: Registration | null;
}
interface Registration {
  readonly workflowId: string;
  readonly revision: number;
  /** Whether it holds a wait on the correlated channel, and the digest a publication must carry for it. */
  readonly waits: boolean;
  readonly only: string | null;
}
interface Question {
  readonly of: Attempt;
  readonly type: string;
  readonly target: string;
  readonly fromMs: number;
  readonly ms: number;
  readonly failure: string | null;
}
const attempts: Attempt[] = [];
let questions: Question[] = [];
/** The registrations shards applied, in the order they answered, and those of each chain. */
const appliedAtShard: Attempt[] = [];
const appliedOf = new Map<string, Attempt[]>();
const underway = new AsyncLocalStorage<Attempt>();

/** Read at the shard's Activity, where addresses are digests; a chain's own Activity names only its chain and revision. */
function registrationOf(type: string, request: unknown): Registration | null {
  if (type !== "registerInShard" && type !== "registerPopulation") return null;
  const { registration } = request as Readonly<{ registration: Readonly<{ workflowId: string; revision: number; addresses: unknown }> }>;
  const { workflowId, revision } = registration;
  if (type === "registerPopulation") return { workflowId, revision, waits: false, only: null };
  const held = (registration.addresses as readonly Readonly<{ message?: Readonly<{ channel: string; only?: string }> }>[])
    .find((address) => address.message?.channel === correlatedKey);
  return { workflowId, revision, waits: held !== undefined, only: held?.message?.only ?? null };
}

const createWorker = Worker.create.bind(Worker);
Worker.create = async (options: WorkerOptions) => {
  if (options.maxCachedWorkflows !== undefined || options.interceptors !== undefined || options.workflowThreadPoolSize !== undefined) {
    throw new Error("the product's Worker options now name what the probe would replace");
  }
  return createWorker({
    ...options,
    maxCachedWorkflows: job.cache,
    ...(job.workflowThreads === undefined ? {} : { workflowThreadPoolSize: job.workflowThreads }),
    interceptors: {
      activity: [(context) => ({
        inbound: {
          async execute(input, next) {
            const { activityType: type, attempt, scheduledTimestampMs: scheduledMs } = context.info;
            const record: Attempt = { type, attempt, scheduledMs, startMs: Date.now(), endMs: null, failure: null,
              registration: registrationOf(type, input.args[0]) };
            attempts.push(record);
            try {
              return await underway.run(record, () => next(input));
            } catch (error) {
              record.failure = message(error);
              throw error;
            } finally {
              record.endMs = Date.now();
              if (type === "registerInShard" && record.failure === null) {
                appliedAtShard.push(record);
                const { workflowId } = record.registration!;
                appliedOf.set(workflowId, [...appliedOf.get(workflowId) ?? [], record]);
              }
            }
          },
        },
      })],
      client: {
        workflow: [{
          async query(input, next) {
            const of = underway.getStore();
            const fromMs = Date.now();
            const from = performance.now();
            let failure: string | null = null;
            try {
              return await next(input);
            } catch (error) {
              failure = error instanceof Error ? error.name : String(error);
              throw error;
            } finally {
              if (of !== undefined) {
                questions.push({ of, type: input.queryType, target: input.workflowExecution.workflowId ?? "", fromMs,
                  ms: performance.now() - from, failure });
              }
            }
          },
        }],
      },
    },
  });
};

type Metrics = ReadonlyMap<string, number>;
/** The counters of `address` whose names `wanted` takes, by name and the labels that say what they count. */
async function metrics(address: string, wanted: RegExp): Promise<Metrics> {
  const sums = new Map<string, number>();
  try {
    const answered = await fetch(`http://${address}/metrics`, { signal: AbortSignal.timeout(10_000) });
    for (const line of (await answered.text()).split("\n")) {
      const name = /^[A-Za-z_:]+/u.exec(line)?.[0];
      if (name === undefined || !wanted.test(name)) continue;
      const labels = [...line.matchAll(/([a-z_]+)="([^"]*)"/gu)]
        .filter(([, label]) => ["operation", "service_name", "resource_exhausted_cause", "resource_exhausted_scope", "status_code"].includes(label!))
        .map(([, , value]) => value!).sort();
      const key = [name, ...labels].join(" ");
      sums.set(key, (sums.get(key) ?? 0) + Number(line.slice(line.lastIndexOf(" ") + 1)));
    }
  } catch (error) {
    sums.set(`unread ${message(error)}`, 1);
  }
  return sums;
}
const workerCounters = () => metrics(workerMetrics, /sticky_cache|workflow_task_replay_latency_(count|sum)|request_failure|request_resource_exhausted/u);
const serverCounters = () => metrics(`127.0.0.1:${String(serverMetricsPort)}`, /(service_errors_resource_exhausted|service_requests)(_total)?$/u);

function grown(before: Metrics, after: Metrics, wanted: (key: string) => boolean = () => true): Readonly<Record<string, number>> {
  return Object.fromEntries([...after].map(([key, value]) => [key, round(value - (before.get(key) ?? 0))] as const)
    .filter(([key, value]) => value !== 0 && wanted(key)));
}
/** What the server's matching service took, all operations together, and what each service refused for its limit. */
function serverDelta(before: Metrics, after: Metrics) {
  const delta = grown(before, after);
  const matching = Object.entries(delta).filter(([key]) => /service_requests/u.test(key) && / matching( |$)/u.test(key));
  return {
    matchingRequests: sum(matching.map(([, value]) => value)),
    refusedForRate: Object.fromEntries(Object.entries(delta).filter(([key]) => key.includes("resource_exhausted"))),
    ...(after.size === 0 || [...after.keys()].some((key) => key.startsWith("unread")) ? { unread: [...after.keys()].slice(0, 3) } : {}),
  };
}

// The stack.

const population = `probe-${jobName}`;
const taskQueue = `bpmn-lean-${population}`;
let environment!: Awaited<ReturnType<TestingSdk["TestWorkflowEnvironment"]["createLocal"]>>;
let worker!: Awaited<ReturnType<typeof createHostWorker>>;
let running: Promise<void> | undefined;
let processes!: ProcessClient;
let ingress!: PopulationClient;
let program!: JsonValue;
let deploymentId = 0;
const failures: string[] = [];
const loopDelay = monitorEventLoopDelay({ resolution: 10 });

async function readProgram(): Promise<Readonly<{ program: JsonValue; digest: string }>> {
  const profileId = "bpmn-2.0.2";
  const bytes = await readFile(new URL("probe/settlement-loop.bpmn", root));
  const profile = JSON.parse(await readFile(new URL(`profiles/${profileId}/profile.json`, root), "utf8")) as
    Readonly<{ bpmn?: Readonly<{ relationships?: readonly string[] }> }>;
  const digest = createHash("sha256").update(bytes).digest("hex");
  const read = await readKernelProgram(
    { bytes, expectedSha256: digest, overlay: null, profile: profileId, limits: { maxBytes: 1024 * 1024, parserDeadlineMs: 5_000 } },
    kernelProfileOptions(profile.bpmn?.relationships ?? []));
  if (read.kind === "refused") throw new Error(`the kernel reader refused the model: ${read.code}`);
  return { program: JSON.parse(JSON.stringify(read.program)) as JsonValue, digest };
}

interface Instance {
  readonly id: string;
  value: string;
  /** Inputs taken: the changing wait's activation is one more. */
  inputs: number;
  busy: boolean;
}
const text = (value: string) => ({ kind: "string", value });

let opened = 0;
let startsUnderWay = 0;
const startsWaiting: (() => void)[] = [];
/** Opens an instance; it is answered once its waits are registered. */
async function open(as: Waiting = "own", value?: string): Promise<Instance> {
  const ordinal = ++opened;
  const instance: Instance = { id: `i-${String(ordinal)}`, value: value ?? (as === "hot" ? hotValue : `R-${String(ordinal).padStart(7, "0")}`),
    inputs: 0, busy: false };
  const held = as === "unset" ? null : as === "invalid" ? { kind: "boolean", value: true } : text(instance.value);
  while (startsUnderWay >= startsAtOnce) await new Promise<void>((resolve) => startsWaiting.push(resolve));
  startsUnderWay += 1;
  try {
    const result = await processes.start({
      workflowId: processInstanceWorkflowId(population, instance.id), program, config,
      start: { kind: "start", commandId: `start-${instance.id}`, instanceId: instance.id,
        variables: held === null ? [] : [{ name: "Property_SettlementReference", value: held }] },
      population: { population, deploymentId },
    });
    if (result.outcome !== "committed") throw new Error(`start of ${instance.id}: ${result.outcome} ${String(result.code)}`);
  } finally {
    startsUnderWay -= 1;
    startsWaiting.shift()?.();
  }
  return instance;
}

/** Writes `value` into the instance's key; answered once its waits are registered, at once when the value stays the same. */
async function give(instance: Instance, value: string): Promise<void> {
  const activation = instance.inputs + 1;
  const result = await processes.deliver(processInstanceWorkflowId(population, instance.id), {
    kind: "deliver", commandId: `key-${instance.id}-${String(activation)}`,
    occurrence: { processInstanceId: instance.id, elementId: "MessageCatch_ReferenceChanged", activation },
    trigger: { kind: "message", channel: changing }, correlation: [], payload: text(value),
  });
  if (result.outcome !== "committed") throw new Error(`input ${String(activation)} of ${instance.id}: ${result.outcome} ${String(result.code)}`);
  instance.inputs = activation;
  instance.value = value;
}

/** An instance with the job's history: `inputs` inputs that write the value it has. An unset or invalid one takes none, or it would have a value. */
async function waitingInstance(as: Waiting = "own"): Promise<Instance> {
  const instance = await open(as);
  if (as === "own" || as === "hot") while (instance.inputs < job.inputs && !late()) await give(instance, instance.value);
  return instance;
}

const jobStarted = Date.now();
let setupStop = Infinity;
const late = () => Date.now() > setupStop;

async function ingressRun() {
  const described = await environment.client.workflow.getHandle(populationIngressWorkflowId(population)).describe();
  return { runId: described.runId, events: described.historyLength, bytes: described.historySize ?? 0,
    pending: (described.raw.pendingActivities ?? []).length };
}

async function quiet(deadlineMs: number): Promise<void> {
  for (const stop = Date.now() + deadlineMs; await ingress.backlog() > 0 || (await ingressRun()).pending > 0;) {
    if (Date.now() > stop) throw new Error("the ingress did not come to rest");
    await sleep(100);
  }
}

// One publication.

const scansRunning = () => attempts.filter((attempt) => attempt.type === "scanPopulation" && attempt.endMs === null);
/** What the chain's shard held of it before `registration`, `null` before its first. */
const heldBefore = ({ workflowId, revision }: Registration): Registration | null =>
  appliedOf.get(workflowId)?.findLast((earlier) => earlier.registration!.revision < revision)?.registration ?? null;
/** The registrations the shards applied, with what each chain held before, so a change's old value counts too. */
function applied(fromMs: number, toMs: number, carries: string) {
  const counts = { opening: 0, change: 0, withdrawal: 0, couldMatter: 0 };
  for (const { registration, endMs } of appliedAtShard.filter((attempt) => attempt.endMs! >= fromMs && attempt.endMs! <= toMs)) {
    if (registration === null || endMs === null) continue;
    const before = heldBefore(registration);
    counts[!registration.waits ? "withdrawal" : before === null ? "opening" : "change"] += 1;
    if ([registration, before].some((held) => held !== null && held.waits && (held.only === null || held.only === carries))) counts.couldMatter += 1;
  }
  return counts;
}

let publications = 0;
interface PublishOptions {
  readonly phase: string;
  readonly reading: Reading;
  readonly kind: string;
  readonly value: string;
  readonly deadlineMs: number;
  /** Metrics are read around it only when nothing else runs, since they then say what it caused. */
  readonly alone: boolean;
}

async function publish({ phase, reading, kind, value, deadlineMs, alone }: PublishOptions) {
  messageScan.variant = readings[reading];
  const ordinal = ++publications;
  const command = {
    commandId: `publish-${String(ordinal)}`, address: { channel: correlated, definition: { deploymentId } },
    criteria: [{ target: { kind: "processVariable", name: keyName }, expected: text(value) }],
    variables: [], mode: "executionsOnly",
  };
  const run = await ingressRun();
  const [workerBefore, serverBefore] = alone ? await Promise.all([workerCounters(), serverCounters()]) : [null, null];
  const attemptsFrom = attempts.length;
  const cpu = process.cpuUsage();
  loopDelay.reset();
  const sentMs = Date.now();
  const sent = performance.now();
  let notTaken = 0;
  let pendingReads = 0;
  let expired = false;

  const answerOf = async () => {
    let outcome: Awaited<ReturnType<PopulationClient["submit"]>>;
    for (;;) {
      try {
        outcome = await ingress.submit("publish", command);
        break;
      } catch (error) {
        if (!(error instanceof Error) || error.name !== "NotTakenError" || expired) throw error;
        notTaken += 1;
        await sleep(200);
      }
    }
    if ("refused" in outcome) throw new Error(`the ingress refused the publication: ${outcome.refused}`);
    if (outcome.kind === "answered") return outcome.answer;
    // The product's own pauses between reads of a pending answer (`PopulationClient.command`), without their spread.
    for (let pause = 200; !expired; pause = Math.min(5_000, pause * 1.5)) {
      pendingReads += 1;
      const answer = await ingress.answered("publish", command, pendingReads);
      if (answer !== null) return answer;
      await sleep(pause);
    }
    return null;
  };
  let timer: NodeJS.Timeout | undefined;
  const pendingAnswer = answerOf();
  pendingAnswer.catch(() => undefined);
  const answer = await Promise.race([pendingAnswer, new Promise<null>((resolve) => { timer = setTimeout(() => { resolve(null); }, deadlineMs); })]);
  clearTimeout(timer);
  expired = answer === null;
  const answeredMs = Date.now();
  const wallMs = round(performance.now() - sent);
  const used = process.cpuUsage(cpu);
  const [workerAfter, serverAfter] = alone ? await Promise.all([workerCounters(), serverCounters()]) : [null, null];
  const after = await ingressRun();

  const own = attempts.slice(attemptsFrom);
  const scans = own.filter((attempt) => attempt.type === "scanPopulation");
  const scan = scans.at(-1);
  const deliver = own.find((attempt) => attempt.type === "deliverPopulation");
  const asked = questions.filter((question) => scans.includes(question.of));
  const reads = asked.filter((question) => question.type === registryLookupQuery.name);
  const chains = asked.filter((question) => question.type === populationMessageQuery.name);
  const resolution = answer === null ? null : answer.resolution as Readonly<{ kind: string; code?: string; target?: Readonly<{ processInstanceId: string }> }>;
  const lasted = (attempt: Attempt | undefined) => attempt === undefined || attempt.endMs === null ? null : attempt.endMs - attempt.startMs;
  const settledMs = deliver?.endMs ?? scan?.endMs ?? null;
  const counted = (of: readonly Question[]) => ({
    attempted: of.length, successful: of.filter((question) => question.failure === null).length,
    neverStarted: of.filter((question) => question.failure === "WorkflowNotFoundError").length, ms: spread(of.map((question) => question.ms)),
    fromFirstToLastMs: of.length === 0 ? 0 : round(Math.max(...of.map((q) => q.fromMs + q.ms)) - Math.min(...of.map((q) => q.fromMs))),
  });
  const entry = {
    phase, ordinal, reading, kind, value, timedOut: answer === null, resolution: resolution?.kind ?? null, code: resolution?.code ?? null,
    target: resolution?.target?.processInstanceId ?? null,
    refusedBeforeAnyEffect: resolution !== null && !["committed", "noMatch", "ambiguous"].includes(resolution.kind) && deliver === undefined,
    sentMs, wallMs,
    steps: {
      toScanOrderedMs: scans[0] === undefined ? null : scans[0].scheduledMs - sentMs,
      scanQueuedMs: scans[0] === undefined ? null : scans[0].startMs - scans[0].scheduledMs,
      scanMs: lasted(scan), shardReadsMs: counted(reads).fromFirstToLastMs, questionsMs: counted(chains).fromFirstToLastMs,
      scanEndToDeliveryMs: deliver === undefined || scan?.endMs == null ? null : deliver.startMs - scan.endMs,
      deliveryMs: lasted(deliver), settledToAnswerMs: settledMs === null || answer === null ? null : answeredMs - settledMs,
    },
    scanAttemptsMs: scans.map((attempt) => (attempt.endMs ?? Date.now()) - attempt.startMs), scanFailures: scans.flatMap((attempt) => attempt.failure ?? []),
    shardReads: counted(reads), questions: counted(chains),
    slow: asked.filter((question) => question.ms >= slowMs).slice(0, 80)
      .map((question) => [question.fromMs - (scan?.startMs ?? sentMs), round(question.ms), question.type === registryLookupQuery.name ? "shard" : "chain"]),
    notTaken, pendingReads,
    ...(scan?.endMs == null ? {} : { registeredWhileScanning: applied(scan.startMs, scan.endMs, correlationKeyDigest({ key: keyName, value })) }),
    ingressRun: { rolledOver: after.runId !== run.runId, addedEvents: after.runId === run.runId ? after.events - run.events : null,
      addedBytes: after.runId === run.runId ? after.bytes - run.bytes : null, events: after.events, bytes: after.bytes },
    cpuMs: round((used.user + used.system) / 1_000), eventLoopP99Ms: round(loopDelay.percentile(99) / 1e6),
    ...(serverBefore === null || serverAfter === null ? {} : { server: serverDelta(serverBefore, serverAfter) }),
    ...(workerBefore === null || workerAfter === null ? {} : { workerCounters: grown(workerBefore, workerAfter) }),
  };
  put("PUB", entry, { everyQuestion: asked.map((question) =>
    [question.fromMs - (scan?.startMs ?? sentMs), round(question.ms), question.type === registryLookupQuery.name ? "s" : "c", question.failure ?? ""]) });
  questions = questions.filter((question) => question.of.endMs === null);
  return entry;
}
type Entry = Awaited<ReturnType<typeof publish>>;

/** After a publication that had no answer in time the ingress still holds it: its next attempt reads with the filter. */
async function release(): Promise<void> {
  messageScan.variant = readings.filter;
  await quiet(4 * 60_000);
  for (const stop = Date.now() + 3 * 60_000; scansRunning().length > 0 && Date.now() < stop;) await sleep(500);
}

// The phases.

let waiting: Instance[] = [];
let others: Instance[] = [];
const defaultDeadlineMs = 120_000;

/** A registration's times on one clock, from the commit that made it due. */
function registrations(fromMs: number, toMs: number) {
  const seen = new Set<string>();
  const kinds: Record<string, { toShard: number[]; toAcknowledged: number[]; attempts: number[] }> = {};
  for (const attempt of attempts) {
    if (attempt.type !== "registerPopulation" || attempt.endMs === null || attempt.failure !== null ||
        attempt.scheduledMs < fromMs || attempt.scheduledMs > toMs) continue;
    const { workflowId, revision } = attempt.registration!;
    const shard = appliedOf.get(workflowId)?.find((held) => held.registration!.revision === revision);
    if (shard?.registration == null || seen.has(`${workflowId} ${String(revision)}`)) continue;
    seen.add(`${workflowId} ${String(revision)}`);
    const first = heldBefore(shard.registration) === null;
    const kind = !shard.registration.waits ? "withdrawal" : first ? "opening" : "change";
    const of = kinds[kind] ??= { toShard: [], toAcknowledged: [], attempts: [] };
    of.toShard.push(shard.endMs! - attempt.scheduledMs);
    of.toAcknowledged.push(attempt.endMs - attempt.scheduledMs);
    of.attempts.push(attempt.attempt);
  }
  return Object.fromEntries(Object.entries(kinds).map(([kind, of]) => [kind, { commitToShardMs: spreadAll(of.toShard.slice(0, 400)),
    commitToAcknowledgedMs: spreadAll(of.toAcknowledged.slice(0, 400)), repeated: of.attempts.filter((attempt) => attempt > 1).length }]));
}

/** What a phase's publications took, those that got as far as an answer apart from those refused before any effect. */
function summary(entries: readonly Entry[]) {
  const groups = new Map<string, Entry[]>();
  for (const entry of entries) {
    const key = `${entry.reading} ${entry.kind} ${entry.timedOut ? "no answer in time" : entry.refusedBeforeAnyEffect ? "refused before any effect" : "answered"}`;
    groups.set(key, [...groups.get(key) ?? [], entry]);
  }
  return Object.fromEntries([...groups].map(([key, of]) => {
    const share = (holds: (entry: Entry) => boolean) => round(of.filter(holds).length / of.length * 100);
    return [key, {
      wallMs: spreadAll(of.map((entry) => entry.wallMs)), scanMs: spreadAll(of.flatMap((entry) => entry.steps.scanMs ?? [])),
      shardReadsMs: spread(of.map((entry) => entry.steps.shardReadsMs)), questionsMs: spread(of.map((entry) => entry.steps.questionsMs)),
      deliveryMs: spread(of.flatMap((entry) => entry.steps.deliveryMs ?? [])),
      shardReads: spread(of.map((entry) => entry.shardReads.attempted))?.p50, questions: spread(of.map((entry) => entry.questions.attempted))?.p50,
      failedReads: sum(of.map((entry) => entry.shardReads.attempted - entry.shardReads.successful - entry.shardReads.neverStarted +
        entry.questions.attempted - entry.questions.successful)),
      publicationsWithSlowQuestions: of.filter((entry) => entry.slow.length > 0).length,
      publicationsRefusedForRate: of.filter((entry) => entry.server !== undefined && Object.keys(entry.server.refusedForRate).length > 0).length,
      voidPercent: {
        ifAnyRegistrationOnTheChannelCounts: share(({ registeredWhileScanning: r }) => r !== undefined && r.opening + r.change + r.withdrawal > 0),
        ifOnlyThoseThatCouldMatchCount: share(({ registeredWhileScanning: r }) => r !== undefined && r.couldMatter > 0),
        byOpening: share(({ registeredWhileScanning: r }) => r !== undefined && r.opening > 0),
        byChange: share(({ registeredWhileScanning: r }) => r !== undefined && r.change > 0),
        byWithdrawal: share(({ registeredWhileScanning: r }) => r !== undefined && r.withdrawal > 0),
      },
      addedBytes: spread(of.flatMap((entry) => entry.ingressRun.addedBytes ?? []))?.p50, cpuMs: spread(of.map((entry) => entry.cpuMs))?.p50,
    }];
  }));
}

function expectation(entry: Entry, expected: string, target: Instance | null): void {
  if (entry.timedOut) return;
  if (entry.resolution !== expected || (target !== null && expected === "committed" && entry.target !== target.id)) {
    failures.push(`${entry.phase}, publication ${String(entry.ordinal)} (${entry.reading} ${entry.kind}) resolved ${String(entry.resolution)} ${String(entry.code)}, expected ${expected}`);
  }
}

const timeLeft = () => jobStarted + jobDeadlineMs - Date.now();
/** The next instance to be matched, from the front; load takes its instances from the back. */
function takeTarget(): Instance {
  const at = waiting.findIndex((instance) => !instance.busy);
  if (at < 0) throw new Error("no instance waits");
  return waiting.splice(at, 1)[0]!;
}

async function compare(phase: Extract<Phase, { do: "compare" }>, entries: Entry[]): Promise<object> {
  const stop = Date.now() + phase.minutes * 60_000;
  const deadlineMs = phase.deadlineMs ?? defaultDeadlineMs;
  const given = new Set<Reading>();
  let rounds = 0;
  for (; rounds < phase.rounds && Date.now() < stop && timeLeft() > deadlineMs + 30_000; rounds += 1) {
    // Another reading begins each round, so none always follows the same one.
    const order = phase.readings.map((_, index) => phase.readings[(index + rounds) % phase.readings.length]!);
    for (const reading of order) for (const kind of phase.kinds) {
      if (given.has(reading) || timeLeft() < deadlineMs + 30_000) continue;
      const target = kind === "match" ? takeTarget() : null;
      const value = target?.value ?? (kind === "hot" ? hotValue : `none-${String(publications)}`);
      const entry = await publish({ phase: phase.label, reading, kind, value, deadlineMs, alone: true });
      entries.push(entry);
      expectation(entry, phase.expect ?? (kind === "match" ? "committed" : kind === "hot" ? "ambiguous" : "noMatch"), target);
      if (entry.timedOut) {
        // One that has no answer within twice the product's bound of a scan attempt will not have one the next time.
        given.add(reading);
        await release();
      }
      if (target !== null && entry.resolution !== "committed" && !entry.timedOut) waiting.push(target);
      else if (target !== null) {
        await quiet(60_000);
        waiting.push(await waitingInstance());
      }
      await quiet(60_000);
      await sleep(pauseMs);
    }
  }
  return { rounds, readingsGivenUp: [...given] };
}

async function series(phase: Extract<Phase, { do: "series" }>, entries: Entry[]): Promise<object> {
  const from = Date.now();
  while (entries.length < phase.count && Date.now() < from + phase.minutes * 60_000 && timeLeft() > 60_000) {
    const entry = await publish({ phase: "series", reading: phase.reading, kind: "miss", value: `none-${String(publications)}`, deadlineMs: defaultDeadlineMs, alone: false });
    entries.push(entry);
    expectation(entry, "noMatch", null);
    if (entry.timedOut) break;
  }
  return { publicationsPerSecond: round(entries.length / ((Date.now() - from) / 1_000)) };
}

async function commits(phase: Extract<Phase, { do: "commits" }>): Promise<object> {
  const stop = Date.now() + phase.minutes * 60_000;
  const changed: number[] = [];
  const unchanged: number[] = [];
  const instance = waiting.at(-1)!;
  for (let at = 0; at < phase.count && Date.now() < stop; at += 1) {
    for (const [value, took] of [[`c-${String(at)}`, changed], [`c-${String(at)}`, unchanged]] as const) {
      const from = performance.now();
      await give(instance, value);
      took.push(performance.now() - from);
      await sleep(150);
    }
  }
  return { callerWaitsForKeyChangeMs: spreadAll(changed), callerWaitsForInputWithoutChangeMs: spreadAll(unchanged) };
}

let lastValue = 0;
async function underLoad(phase: Extract<Phase, { do: "load" }>, entries: Entry[]): Promise<object> {
  const label = `${String(phase.changes)} changes and ${String(phase.openings)} openings a second`;
  const done = { changes: 0, openings: 0, skipped: 0, failed: [] as string[] };
  const took: number[] = [];
  const under = new Set<Promise<void>>();
  /** An open loop: an arrival never waits for the one before it, and one beyond 64 under way is skipped and counted. */
  const every = (rate: number, work: () => Promise<void>): (() => void) => {
    if (rate === 0) return () => undefined;
    const timer = setInterval(() => {
      if (under.size >= 64) {
        done.skipped += 1;
        return;
      }
      const one: Promise<void> = work().catch((error: unknown) => { done.failed.push(message(error)); }).finally(() => { under.delete(one); });
      under.add(one);
    }, 1_000 / rate);
    return () => { clearInterval(timer); };
  };
  const from = Date.now();
  const stops = [
    every(phase.changes, async () => {
      const instance = waiting.findLast((candidate) => !candidate.busy);
      if (instance === undefined) return;
      instance.busy = true;
      const at = performance.now();
      try {
        await give(instance, `changed-${String(++lastValue)}`);
        done.changes += 1;
        took.push(performance.now() - at);
      } finally {
        instance.busy = false;
        // To the front of those that change next, so the same few do not change all the time.
        const held = waiting.indexOf(instance);
        if (held >= 0) waiting.splice(Math.floor(waiting.length / 2), 0, waiting.splice(held, 1)[0]!);
      }
    }),
    every(phase.openings, async () => {
      waiting.push(await open());
      done.openings += 1;
    }),
  ];
  const seconds: Record<string, number> = {};
  try {
    for (const reading of phase.readings) {
      const begun = Date.now();
      const publicationsUntil = begun + (reading === "today" ? 45_000 : phase.seconds * 1_000);
      for (let at = 0; Date.now() < publicationsUntil && timeLeft() > defaultDeadlineMs + 30_000; at += 1) {
        const target = at % 2 === 0 ? takeTarget() : null;
        const entry = await publish({ phase: label, reading, kind: target === null ? "miss" : "match", value: target?.value ?? `none-${String(publications)}`,
          deadlineMs: defaultDeadlineMs, alone: false });
        entries.push(entry);
        expectation(entry, target === null ? "noMatch" : "committed", target);
        if (entry.timedOut) {
          await release();
          break;
        }
        await sleep(250);
      }
      seconds[reading] = round((Date.now() - begun) / 1_000);
    }
  } finally {
    for (const stop of stops) stop();
    await Promise.race([Promise.all(under), sleep(30_000)]);
  }
  const lasted = (Date.now() - from) / 1_000;
  return { ...done, failed: done.failed.length, firstFailures: done.failed.slice(0, 3), secondsByReading: seconds,
    reached: { changesPerSecond: round(done.changes / lasted), openingsPerSecond: round(done.openings / lasted) },
    callerWaitsForKeyChangeMs: spreadAll(took.slice(0, 400)), waitingAtTheEnd: waiting.length };
}

/** When the server recorded, in the chain's history, the answer to the registration ordered at `scheduledMs`, and the Workflow Task after it. */
async function heardBy(instance: Instance, scheduledMs: number) {
  const history = await environment.client.workflow.getHandle(processInstanceWorkflowId(population, instance.id)).fetchHistory();
  const at = (event: NonNullable<typeof history.events>[number]) => Number(String(event.eventTime?.seconds)) * 1_000 + (event.eventTime?.nanos ?? 0) / 1e6;
  const events = history.events ?? [];
  const ordered = events.find((event) => event.activityTaskScheduledEventAttributes?.activityType?.name === "registerPopulation" && Math.abs(at(event) - scheduledMs) < 2);
  if (ordered === undefined) return null;
  const answered = events.findIndex((event) => String(event.activityTaskCompletedEventAttributes?.scheduledEventId) === String(ordered.eventId));
  if (answered < 0) return null;
  const heard = events.slice(answered).find((event) => event.workflowTaskCompletedEventAttributes != null);
  return { acknowledgedMs: at(events[answered]!), heardMs: heard === undefined ? null : at(heard) };
}

async function race(phase: Extract<Phase, { do: "race" }>, entries: Entry[]): Promise<object> {
  const stop = Date.now() + phase.minutes * 60_000;
  const records: object[] = [];
  const verdicts: Record<string, number> = {};
  const windows = { toShard: [] as number[], toAcknowledged: [] as number[], toHeard: [] as number[] };
  let rounds = 0;
  for (; rounds < phase.rounds && Date.now() < stop && timeLeft() > defaultDeadlineMs + 30_000; rounds += 1) {
    for (const reading of phase.readings) {
      const instance = takeTarget();
      const oldValue = instance.value;
      const newValue = `new-${String(++lastValue)}`;
      const attemptsFrom = attempts.length;
      // The change is sent before, during and after the first publication's round, as the rounds go on.
      const offsetMs = (rounds % 10) * (reading === "filter" ? 40 : 400) - (reading === "filter" ? 60 : 400);
      const publishing = async (value: string, kind: string) => {
        const entry = await publish({ phase: "race", reading, kind, value, deadlineMs: defaultDeadlineMs, alone: false });
        entries.push(entry);
        return entry;
      };
      const change = async () => {
        const sentMs = Date.now();
        const outcome = await give(instance, newValue).then(() => "committed", message);
        return { sentMs, answeredMs: Date.now(), outcome };
      };
      const [old, changed] = await Promise.all([
        (async () => { await sleep(Math.max(0, -offsetMs)); return publishing(oldValue, "old value"); })(),
        (async () => { await sleep(Math.max(0, offsetMs)); return change(); })(),
      ]);
      const fresh = old.resolution === "committed" ? null : await publishing(newValue, "new value");
      await quiet(60_000);
      const own = (type: string) => attempts.slice(attemptsFrom).filter((attempt) => attempt.type === type &&
        attempt.registration?.workflowId === processInstanceWorkflowId(population, instance.id));
      const registered = changed.outcome === "committed" ? own("registerPopulation").find((attempt) => attempt.endMs !== null && attempt.failure === null) : undefined;
      const shardMs = own("registerInShard").find((attempt) => attempt.registration?.revision === registered?.registration?.revision)?.endMs ?? null;
      const heard = registered === undefined ? null : await heardBy(instance, registered.scheduledMs).catch((error: unknown) => {
        failures.push(`reading when the chain heard: ${message(error)}`);
        return null;
      });
      const commitMs = registered?.scheduledMs ?? null;
      const scanOf = (entry: Entry | null) => {
        if (entry === null || entry.steps.toScanOrderedMs === null || entry.steps.scanQueuedMs === null || entry.steps.scanMs === null) return null;
        const startMs = entry.sentMs + entry.steps.toScanOrderedMs + entry.steps.scanQueuedMs;
        return { startMs, endMs: startMs + entry.steps.scanMs };
      };
      const [oldScan, freshScan] = [scanOf(old), scanOf(fresh)];
      // Whether a publication missed an instance that waited with its value throughout, which none may, or only while the value passed on.
      const verdict = old.resolution === "committed" ? "the old value matched"
        : oldScan !== null && commitMs !== null && oldScan.endMs < commitMs ? "WRONG: the old value was missed before the change"
        : fresh?.resolution === "committed" ? "the old value was missed, the new one matched"
        : freshScan !== null && shardMs !== null && freshScan.startMs > shardMs ? "WRONG: the new value was missed after the shard held it"
        : "both missed while the change was under way";
      verdicts[`${reading}: ${verdict}`] = (verdicts[`${reading}: ${verdict}`] ?? 0) + 1;
      if (verdict.startsWith("WRONG")) failures.push(`race ${String(rounds)} (${reading}): ${verdict}`);
      if (commitMs !== null) {
        if (shardMs !== null) windows.toShard.push(shardMs - commitMs);
        if (registered?.endMs != null) windows.toAcknowledged.push(registered.endMs - commitMs);
        if (heard?.heardMs != null) windows.toHeard.push(heard.heardMs - commitMs);
      }
      const since = (ms: number | null | undefined) => commitMs === null || ms == null ? null : round(ms - commitMs);
      const record = { reading, offsetMs, verdict, change: changed.outcome,
        fromTheCommitMs: { changeSent: since(changed.sentMs), shard: since(shardMs), ingressAcknowledged: since(registered?.endMs),
          chainHeard: since(heard?.heardMs), changeAnswered: since(changed.answeredMs),
          oldScan: [since(oldScan?.startMs), since(oldScan?.endMs)], newScan: [since(freshScan?.startMs), since(freshScan?.endMs)] },
        old: [old.resolution, old.code], new: fresh === null ? null : [fresh.resolution, fresh.code] };
      records.push(record);
      put("RACE", record);
      if (old.resolution === "committed" || fresh?.resolution === "committed") waiting.push(await waitingInstance());
      else waiting.push(instance);
      await quiet(60_000);
      await sleep(reading === "filter" ? 500 : pauseMs);
    }
  }
  return { rounds, verdicts, commitToShardMs: spreadAll(windows.toShard), commitToAcknowledgedMs: spreadAll(windows.toAcknowledged),
    commitToHeardByTheChainMs: spreadAll(windows.toHeard) };
}

async function openMore(count: number, as: (at: number) => Waiting, into: Instance[], deadlineMs: number, label: string): Promise<object> {
  setupStop = Date.now() + deadlineMs;
  const from = Date.now();
  const failed: string[] = [];
  let claimed = 0;
  let done = 0;
  await Promise.all(Array.from({ length: Math.min(lanes, count) }, async () => {
    while (claimed < count && failed.length < 50 && !late()) {
      const at = claimed++;
      try {
        const kind = as(at);
        const instance = await waitingInstance(kind);
        (kind === "own" ? into : others).push(instance);
        done += 1;
        if (done % Math.max(1, Math.floor(count / 10)) === 0) console.log(`${label} ${String(done)}/${String(count)} after ${String(round((Date.now() - from) / 1_000))} s`);
      } catch (error) {
        failed.push(message(error));
      }
    }
  }));
  setupStop = Infinity;
  const seconds = (Date.now() - from) / 1_000;
  const inputs = into.map((instance) => instance.inputs);
  return { opened: done, seconds: round(seconds), perSecond: round(done / seconds), failed: failed.length, firstFailures: failed.slice(0, 5),
    inputsOfAnInstance: spread(inputs) };
}

/** What the registry shards hold on the correlated channel, asked as a publication without a key would ask. */
async function registeredWaits(): Promise<Readonly<{ chains: number; shards: number }>> {
  const lookup = { kind: "message" as const, name: null, channel: correlatedKey, deployments: [deploymentId] };
  let [chains, shards] = [0, 0];
  for (let shard = 0; shard < registryCapacity.shards; shard += 1) {
    const handle = environment.client.workflow.getHandle(registryShardWorkflowId(population, shard));
    try {
      let after: string | null = null;
      for (let more = true; more;) {
        const page: Readonly<{ chains: readonly string[]; more: boolean }> = await handle.query(registryLookupQuery, lookup, after);
        chains += page.chains.length;
        after = page.chains.at(-1) ?? after;
        more = page.more;
      }
      shards += 1;
    } catch (error) {
      if (!(error instanceof Error) || error.name !== "WorkflowNotFoundError") throw error;
    }
  }
  return { chains, shards };
}

let current: { readonly phase: Phase; readonly entries: Entry[]; readonly fromMs: number } | null = null;
let peakRssMiB = 0;
const watch = setInterval(() => { peakRssMiB = Math.max(peakRssMiB, Math.round(process.memoryUsage().rss / 1_048_576)); }, 5_000);
watch.unref();

function reportPhase(result: object, stopped: string | null): void {
  if (current === null) return;
  const { phase, entries, fromMs } = current;
  put("CELL", { phase, stopped, waiting: waiting.length, alsoWaiting: others.length, cache: job.cache, inputs: job.inputs, seconds: round((Date.now() - fromMs) / 1_000),
    result, publications: summary(entries), registrations: registrations(fromMs, Date.now()),
    worker: { cachedWorkflows: worker.getStatus().numCachedWorkflows, peakRssMiB } });
  current = null;
}

async function perform(phase: Phase): Promise<void> {
  const entries: Entry[] = [];
  current = { phase, entries, fromMs: Date.now() };
  const [workerBefore, serverBefore] = await Promise.all([workerCounters(), serverCounters()]);
  try {
    const result = await (async () => {
      switch (phase.do) {
        case "compare": return compare(phase, entries);
        case "series": return series(phase, entries);
        case "commits": return commits(phase);
        case "load": return underLoad(phase, entries);
        case "race": return race(phase, entries);
        case "open": return openMore(phase.count, () => phase.as, waiting, 5 * 60_000, "OPEN");
      }
    })();
    const [workerAfter, serverAfter] = await Promise.all([workerCounters(), serverCounters()]);
    reportPhase({ ...result, server: serverDelta(serverBefore, serverAfter), workerCounters: grown(workerBefore, workerAfter) }, null);
  } catch (error) {
    failures.push(`phase ${phase.do}: ${message(error)}`);
    reportPhase({}, message(error));
    await release().catch((left: unknown) => { failures.push(`after phase ${phase.do}: ${message(left)}`); });
  }
}

let finished = false;
function finish(stopped: string | null): number {
  if (finished) return failures.length === 0 ? 0 : 1;
  finished = true;
  if (current !== null) reportPhase({}, stopped ?? "ended early");
  put("JOB", { stopped, failures: failures.slice(0, 40), failureCount: failures.length, minutes: round((Date.now() - jobStarted) / 60_000), peakRssMiB, publications });
  for (const failure of failures.slice(0, 10)) console.log(`::error title=measurement failed::${failure}`);
  return failures.length === 0 ? 0 : 1;
}

async function measure(): Promise<void> {
  put("MACHINE", { node: process.version, cpus: availableParallelism(), memoryMiB: Math.round(totalmem() / 1_048_576),
    heapLimitMiB: Math.round(getHeapStatistics().heap_size_limit / 1_048_576), settings: { ...job, phases: job.phases.length } });
  Runtime.install({ telemetryOptions: { metrics: { prometheus: { bindAddress: workerMetrics } } } });
  loopDelay.enable();
  const downloadDir = fileURLToPath(new URL(".cache/temporal-cli/", root));
  mkdirSync(downloadDir, { recursive: true });
  environment = await TestWorkflowEnvironment.createLocal({
    server: {
      executable: { type: "cached-download", version: temporalCliVersion, downloadDir },
      extraArgs: ["--metrics-port", String(serverMetricsPort),
        // The development server keeps 8,096 histories in memory by its own setting, fewer than the widest cell has Workflows.
        "--dynamic-config-value", "history.hostLevelCacheMaxSize=32768",
        ...(job.raisedLimits ?? []).flatMap((limit) => ["--dynamic-config-value", `${limit}=100000`])],
    },
    client: { identity: "bpmn-lean-probe" },
  });
  worker = await createHostWorker({
    connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000, effects: async () => ({ kind: EffectResultKind.Success, outputs: [] }),
  });
  running = worker.run();
  running.catch((error: unknown) => {
    failures.push(`the Worker stopped: ${message(error)}`);
    process.exit(finish("the Worker stopped"));
  });
  processes = new ProcessClient(environment.client, taskQueue);
  ingress = new PopulationClient(environment.client, taskQueue, population, config);
  const model = await readProgram();
  program = model.program;
  const deployed = await ingress.registerDeployment({ deploymentRequestId: population, digest: model.digest, program });
  if (!("deploymentId" in deployed)) throw new Error(`deployment refused: ${deployed.refused}`);
  deploymentId = deployed.deploymentId;

  const from = Date.now();
  const kindOf = (at: number): Waiting => job.keys === "hot" ? (at % (job.waiting / 10) === 0 ? "own" : "hot")
    : job.keys === "unset" && at % 100 === 50 ? "unset" : "own";
  const setup = await openMore(job.waiting, kindOf, waiting, setupDeadlineMs, "SETUP");
  await quiet(120_000);
  const [registered, run] = [await registeredWaits(), await ingressRun()];
  const counters = [...(await serverCounters()).keys()];
  put("SETUP", { ...setup, serverCounters: { read: counters.length, some: counters.filter((key) => key.includes(" matching")).slice(0, 6) }, asked: job.waiting, own: waiting.length, others: others.length, registeredWaits: registered.chains, registryShards: registered.shards,
    ingressRun: { events: run.events, bytes: run.bytes }, cachedWorkflows: worker.getStatus().numCachedWorkflows, peakRssMiB,
    registrations: registrations(from, Date.now()) });
  if (registered.chains !== job.waiting) failures.push(`the registry holds ${String(registered.chains)} waits, not ${String(job.waiting)}`);
  if (waiting.length === 0) throw new Error("no instance waits");
  await sleep(5_000);
  for (const phase of job.phases) {
    if (timeLeft() < 60_000) {
      put("SKIPPED", { phase, why: "the job's time was used" });
      continue;
    }
    await perform(phase);
  }
}

const deadline = setTimeout(() => { process.exit(finish("the job's deadline passed")); }, jobDeadlineMs);
for (const signal of ["SIGTERM", "SIGINT"] as const) process.on(signal, () => { process.exit(finish(signal)); });

let status: number;
try {
  await measure();
  status = finish(null);
} catch (error) {
  console.error(error);
  failures.push(message(error));
  status = finish("the probe failed");
}
clearTimeout(deadline);
try {
  worker?.shutdown();
  await Promise.race([running?.then(() => environment.teardown()), sleep(30_000)]);
} catch (error) {
  console.log(`teardown: ${message(error)}`);
}
process.exit(status);
