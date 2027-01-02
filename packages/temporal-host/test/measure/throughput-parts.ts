/**
 * The parts of the measured system as processes of their own: Temporal and PostgreSQL in the containers that the job started,
 * each engine Worker in a container with a fixed share of a processor, and this process, which plays people and senders.
 * Processor time and memory are read from the control group of each container (Linux alone).
 */
import { execFile } from "node:child_process";
import { appendFileSync } from "node:fs";
import { open, readFile, rm, stat, type FileHandle } from "node:fs/promises";
import { availableParallelism, tmpdir, totalmem } from "node:os";
import { join } from "node:path";
import { performance, type EventLoopUtilization } from "node:perf_hooks";
import { promisify } from "node:util";

import { Client, Connection, WorkflowNotFoundError } from "@temporalio/client";

import { kindOf, sleep } from "./throughput-load.ts";

const run = promisify(execFile);
/** What a container has written since `sinceMs`, to both of its outputs. */
/** `isTimed` puts the time of the machine before each line. */
export const logsOf = async (name: string, sinceMs: number, isTimed = false): Promise<string> => {
  const { stdout, stderr } = await run("docker", ["logs", ...isTimed ? ["--timestamps"] : [], "--since", new Date(sinceMs).toISOString(), name], { timeout: 60_000, maxBuffer: 536_870_912 });
  return `${stdout}\n${stderr}`;
};
export const docker = async (...args: readonly string[]): Promise<string> => (await run("docker", args, { timeout: 60_000, maxBuffer: 16_777_216 })).stdout.trim();

const effects = JSON.stringify([{ protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1",
  technicalFailures: 0, result: { kind: "success", localPatch: [] } }]);

export const workerEnvironment = (queue: string, index: number): Readonly<Record<string, string>> => ({
  BPMN_TEMPORAL_ADDRESS: address, BPMN_TEMPORAL_TLS: "off", BPMN_TEMPORAL_NAMESPACE: namespace, BPMN_TEMPORAL_TASK_QUEUE: queue,
  BPMN_WORKER_IDENTITY: `worker-${String(index)}`, BPMN_WORKER_HEALTH_PORT: String(9_100 + index), BPMN_WORKER_SCRIPT_TIMEOUT_MS: "5000",
  BPMN_WORKER_EFFECTS_JSON: effects,
  ...Object.fromEntries(["INTAKE_MOST", "INTAKE_REST", "INTAKE_PER_SECOND", "INTAKE_BRAKE_MS", "INTAKE_RUN_EVENTS", "INTAKE_CARRIES", "INTAKE_BYTES_AN_EVENT", "INTAKE_SETTLE_MS", "INTAKE_SILENCE_MS", "INTAKE_WAITS_MS"].flatMap((name) => process.env[name] === undefined ? [] : [[name, process.env[name]]])) });
/** One word for the workflow, by the name that the job gives it. */
export const output = (name: string, word: string): void => { if (name !== "" && process.env["GITHUB_OUTPUT"] !== undefined) appendFileSync(process.env["GITHUB_OUTPUT"], `${name}=${word}\n`); };

/** What a job needs once before its first population: the product's own program registers the Namespace, and every part of the server has to learn of it. */
export async function prepared(): Promise<void> {
  console.log(`READING machine ${JSON.stringify({ processors: availableParallelism(), memoryMiB: Math.round(totalmem() / 1_048_576), node: process.version, store: process.env["STORE"] ?? "not said" })}`);
  await run(process.execPath, [workerProgram, "initialize-fresh-namespace", "--retention-seconds", "86400"], { env: { PATH: process.env["PATH"], ...workerEnvironment("first", 0) }, timeout: 120_000 });
  const beganMs = Date.now();
  await sleep(5_000);
  const client = new Client({ connection: await Connection.connect({ address }), namespace });
  for (let known = 0; known < 5;) {
    const isKnown = await client.workflow.getHandle(`nobody-${String(known)}`).describe().then(() => false, (error: unknown) => error instanceof WorkflowNotFoundError);
    known = isKnown ? known + 1 : 0;
    if (Date.now() - beganMs > 90_000) throw new Error("the server does not know the new Namespace after 90 s");
    await sleep(500);
  }
  console.log(`READING the Namespace ${namespace} is there, and known ${String(Math.round((Date.now() - beganMs) / 1_000))} s after its registration`);
}

/**
 * The length of the periods in which a container may use its share, in microseconds. In Docker's own of 100,000 an eighth of a processor is
 * used up after 12 ms and the Worker stands still for 88; the baseline of 1 January 2027 was measured so.
 */
export const period = { fine: 20_000, usual: 100_000 };
export const address = process.env["TEMPORAL_ADDRESS"] ?? "127.0.0.1:7233";
export const namespace = "throughput";
export const workerProgram = "packages/temporal-host/dist/evaluation-worker-main.js";

export type Shares = number | readonly number[];
const shareOf = (share: Shares, at: number): number => typeof share === "number" ? share : share[at] ?? 0;

/** The engine Workers of one phase, the product's own program in the product's own base image. */
export class Workers {
  readonly names: string[] = [];
  /** Those that the trial itself ended and did not start again. */
  readonly #ended = new Set<string>();
  readonly #image: string;

  constructor(image: string) { this.#image = image; }

  /** Starts `count` further ones without a limit, so that it takes no longer than it must, or each with `bornWith` of a processor from its first moment. */
  async start(queue: string, count: number, more: (index: number) => Readonly<Record<string, string>> = () => ({}), bornWith?: number, flags: readonly string[] = []): Promise<void> {
    const first = this.names.length + 1;
    for (let index = first; index < first + count; index += 1) {
      const name = `worker-${String(index)}`;
      await docker("run", "--detach", "--init", "--name", name, "--network", "host", ...bornWith === undefined ? [] : ["--cpu-period", String(period.fine), "--cpu-quota", String(Math.round(bornWith * period.fine))], "--volume", `${process.cwd()}:${process.cwd()}`, "--workdir", process.cwd(),
        ...Object.entries({ ...workerEnvironment(queue, index), ...more(index) }).flatMap(([key, value]) => ["--env", `${key}=${value}`]), this.#image, "node", ...flags, workerProgram);
      this.names.push(name);
    }
    for (let index = first; index < first + count; index += 1) await this.#ready(`worker-${String(index)}`, Date.now() + (bornWith === undefined ? 90_000 : 240_000));
  }
  async #ready(name: string, until: number): Promise<void> {
    while (!await fetch(`http://127.0.0.1:${String(9_100 + Number(name.slice("worker-".length)))}/readyz`, { signal: AbortSignal.timeout(5_000) }).then(({ status }) => status === 204, () => false)) {
      if (Date.now() > until) throw new Error(`${name} is not ready: ${await docker("logs", "--tail", "20", name)}`);
      await sleep(500);
    }
  }
  /** Ends these, by a kill or as an operator stops them; each keeps its container and its share, and `again` starts it. */
  async halt(names: readonly string[], how: "kill" | "stop"): Promise<void> { for (const name of names) this.#ended.add(name); await Promise.all(names.map(async (name) => await docker(how, name))); }
  async again(names: readonly string[]): Promise<void> {
    for (const name of names) { await docker("start", name); this.#ended.delete(name); }
    for (const name of names) await this.#ready(name, Date.now() + 90_000);
  }

  /** Gives each of them `share` of one processor from now on, or each its own one. */
  async limit(share: Shares, every: number = period.fine): Promise<void> {
    for (const [at, name] of this.names.entries()) await docker("update", "--cpu-period", String(every), "--cpu-quota", String(Math.round(shareOf(share, at) * every)), name);
  }

  /** Lets them stand still, as a brake that the measurement must see. */
  async pause(isPaused: boolean): Promise<void> {
    for (const name of this.names) await docker(isPaused ? "pause" : "unpause", name);
  }

  /** What the Workers said since they started, by kind, and how often; each Query without an answer is one of them. */
  async words(): Promise<Readonly<Record<string, number>>> {
    const told = new Map<string, number>();
    for (const name of this.names) {
      for (const line of (await docker("logs", name).catch((error: unknown) => String(error))).split("\n")) {
        if (!/INTAKE|WARN|ERROR|rror:/u.test(line)) continue;
        // Why a Worker fails a Task stands far behind in its line.
        const why = line.includes("Failing workflow task") ? ` ${/message: \\?"([^"]{0,200})/u.exec(line)?.[1] ?? line.slice(260, 460)}` : "";
        const kind = kindOf(line.replaceAll(/\u001b\[[0-9;]*m/gu, "").slice(0, 260)) + why.replaceAll(/\d+/gu, "#");
        told.set(kind, (told.get(kind) ?? 0) + 1);
      }
    }
    return Object.fromEntries([...told].sort(([, left], [, right]) => right - left).slice(0, 12));
  }

  /** All that one of them said. */
  async log(name: string): Promise<string> { return await docker("logs", name); }

  /** Lets one of them stand still; what it was given stays with it. */
  async pauseOne(name: string, isPaused: boolean): Promise<void> { await docker(isPaused ? "pause" : "unpause", name); }

  async stop(): Promise<void> {
    for (const name of this.names) {
      const state = await docker("inspect", "--format", "{{.State.Status}} {{.State.ExitCode}}", name).catch(() => "gone");
      if (this.#ended.has(name)) console.log(`READING ${name} was ended by the trial and not started again: ${state}`);
      else if (!/^(running|paused) /u.test(state)) console.log(`READING ${name} ENDED BY ITSELF: ${state} ${await docker("logs", "--tail", "20", name).catch(() => "")}`);
      await docker("rm", "--force", name).catch(() => "");
    }
    this.names.length = 0;
    this.#ended.clear();
  }
}

export interface Sample {
  readonly atMs: number;
  /** Seconds of processor time by container, and how long the container was held back at its share. */
  readonly used: ReadonlyMap<string, { readonly cpuS: number; readonly heldBackS: number; readonly memoryMiB: number; readonly periods?: number; readonly fullPeriods?: number }>;
  /** `taken` is the time in which the machine had work and its host gave it no processor; it is a part of `busy`. */
  readonly machine: { readonly busy: number; readonly disk: number; readonly taken: number; readonly all: number };
  readonly loop: EventLoopUtilization;
  readonly ownS: number;
}

const groups = new Map<string, string>();
/** The control group of a running container, by the container's identifier, since a name is used again. */
export async function groupOf(name: string): Promise<string> {
  const [id, pid] = (await docker("inspect", "--format", "{{.Id}} {{.State.Pid}}", name)).split(" ");
  const known = groups.get(id!);
  if (known !== undefined) return known;
  const path = /^0::(.+)$/mu.exec(await readFile(`/proc/${pid!}/cgroup`, "utf8"))?.[1];
  if (path === undefined) throw new Error(`the control group of ${name} is not known`);
  groups.set(id!, `/sys/fs/cgroup${path}`);
  return `/sys/fs/cgroup${path}`;
}

export async function sampled(names: readonly string[]): Promise<Sample> {
  const used = new Map(await Promise.all(names.map(async (name) => {
    const group = await groupOf(name);
    const stat = await readFile(`${group}/cpu.stat`, "utf8");
    const of = (field: string): number => Number(new RegExp(`^${field} (\\d+)$`, "mu").exec(stat)?.[1] ?? 0) / 1_000_000;
    return [name, { cpuS: of("usage_usec"), heldBackS: of("throttled_usec"), memoryMiB: Math.round(Number(await readFile(`${group}/memory.current`, "utf8")) / 1_048_576), periods: of("nr_periods") * 1_000_000, fullPeriods: of("nr_throttled") * 1_000_000 }] as const;
  })));
  const [user = 0, nice = 0, system = 0, idle = 0, disk = 0, irq = 0, softirq = 0, steal = 0] =
    (await readFile("/proc/stat", "utf8")).split("\n")[0]!.trim().split(/\s+/u).slice(1).map(Number);
  const busy = user + nice + system + irq + softirq + steal;
  const own = process.cpuUsage();
  return { atMs: Date.now(), used, machine: { busy, disk, taken: steal, all: busy + idle + disk }, loop: performance.eventLoopUtilization(), ownS: (own.user + own.system) / 1_000_000 };
}

/** Writes 4 KiB each second and waits until the disk has them, as a database does for each commit, and keeps how long that took. */
export class Disk {
  readonly #took: { readonly atMs: number; readonly ms: number }[] = [];
  #isOver = false;
  #ended: Promise<void> = Promise.resolve();
  static readonly #path = join(tmpdir(), "intake-disk");
  /** Says with it whether the containers' own files lie on the same disk; else it tells nothing of the database's. */
  static async begin(): Promise<Disk> {
    const disk = new Disk();
    const file = await open(Disk.#path, "w");
    const root = await docker("info", "--format", "{{.DockerRootDir}}");
    const [own, theirs] = [(await stat(Disk.#path)).dev, await stat(root).then(({ dev }) => dev, () => null)];
    console.log(`READING the disk that is tried is ${own === theirs ? "the one that holds the containers" : `NOT KNOWN TO BE the one that holds the containers (${String(own)}, ${String(theirs)})`}`);
    disk.#ended = disk.#run(file);
    return disk;
  }
  async #run(file: FileHandle): Promise<void> {
    const block = Buffer.alloc(4_096, 1);
    while (!this.#isOver) {
      const from = performance.now();
      await file.write(block, 0, block.length, 0);
      await file.datasync();
      const ms = performance.now() - from;
      this.#took.push({ atMs: Date.now(), ms });
      await sleep(Math.max(0, 1_000 - ms));
    }
    await file.close();
    await rm(Disk.#path);
  }
  /** Milliseconds of each try that ended between the two. */
  between(fromMs: number, toMs: number): readonly number[] { return this.#took.filter(({ atMs }) => atMs >= fromMs && atMs < toMs).map(({ ms }) => ms); }
  async end(): Promise<void> { this.#isOver = true; await this.#ended; }
}

/** Milliseconds that one of the server's writes of a Workflow took, by its own counters. */
export const writeMsOf = (more: Readonly<Record<string, number>>): number | null => {
  const of = (what: string): number => Object.entries(more).filter(([key]) => key.includes(`persistence_latency`) && key.includes(`${what} `)).reduce((sum, [, value]) => sum + value, 0);
  return of("_count") === 0 ? null : Math.round(of("_sum") / of("_count") * 100_000) / 100;
};

/** The processor time of each thread of a container so far, by its number and name; empty where the system does not tell. */
export async function threadsOf(name: string): Promise<ReadonlyMap<string, number>> {
  try {
    const ids = (await readFile(`${await groupOf(name)}/cgroup.threads`, "utf8")).trim().split("\n");
    // The time of a thread alone stands under `task`; a hundredth of a second is the kernel's unit.
    return new Map((await Promise.all(ids.map(async (id) => {
      const stat = await readFile(`/proc/${id}/task/${id}/stat`, "utf8").catch(() => null);
      if (stat === null) return [];
      const [named, rest] = [stat.slice(stat.indexOf("(") + 1, stat.lastIndexOf(")")), stat.slice(stat.lastIndexOf(")") + 2).split(" ")];
      return [[`${named} ${id}`, (Number(rest[11]) + Number(rest[12])) / 100] as const];
    }))).flat());
  } catch { return new Map(); }
}
/** The three that used most of `seconds`, in percent of a processor: where the first is near 100 the Workflows' own thread is full, whatever the Worker may use. */
export const busiest = (from: ReadonlyMap<string, number>, to: ReadonlyMap<string, number>, seconds: number): readonly (readonly [string, number])[] =>
  [...to].map(([name, s]) => [name, Math.round((s - (from.get(name) ?? 0)) / seconds * 100)] as const).sort(([, left], [, right]) => right - left).slice(0, 3);

const percent = (value: number): number => Math.round(value * 1_000) / 10;

/** How many processors a running container may use, by its control group. */
export async function processorsOf(name: string): Promise<number> {
  const [quota, every] = (await readFile(`${await groupOf(name)}/cpu.max`, "utf8")).trim().split(" ");
  return quota === "max" ? availableParallelism() : Number(quota) / Number(every);
}

/** Which part is full first: only where it is the engine Workers does the number of finished instances tell of them. */
export type Full = "the workers" | "the machine" | "the senders" | "nothing";

export function useOf(from: Sample, to: Sample, share: Shares) {
  const seconds = (to.atMs - from.atMs) / 1_000;
  const parts = [...to.used].map(([name, { cpuS, heldBackS, memoryMiB }]) => {
    const before = from.used.get(name);
    return { name, processors: Math.round((cpuS - (before?.cpuS ?? 0)) / seconds * 100) / 100, heldBackS: Math.round(heldBackS - (before?.heldBackS ?? 0)), memoryMiB };
  });
  const workers = parts.filter(({ name }) => name.startsWith("worker-")).map(({ processors }, at) => processors / shareOf(share, at));
  const workerSeconds = [...to.used].filter(([name]) => name.startsWith("worker-")).map(([name, { cpuS }]) => Math.round((cpuS - (from.used.get(name)?.cpuS ?? 0)) * 100) / 100);
  const all = to.machine.all - from.machine.all;
  const machine = (to.machine.busy - from.machine.busy) / all;
  const senders = performance.eventLoopUtilization(to.loop, from.loop).utilization;
  const mean = workers.reduce((sum, value) => sum + value, 0) / workers.length;
  const full: Full = machine >= 0.9 ? "the machine" : senders >= 0.8 ? "the senders" : mean >= 0.9 ? "the workers" : "nothing";
  return { full, workerSeconds, workersOfTheirSharePercent: workers.map(percent), machinePercent: percent(machine), waitingForDiskPercent: percent((to.machine.disk - from.machine.disk) / all), takenByTheHostPercent: percent((to.machine.taken - from.machine.taken) / all),
    senders: { loopPercent: percent(senders), processors: Math.round((to.ownS - from.ownS) / seconds * 100) / 100, memoryMiB: Math.round(process.memoryUsage().rss / 1_048_576) }, parts };
}
export type Use = ReturnType<typeof useOf>;
/** How much of its share a container used between two samples, not rounded to hundredths of a processor as in `useOf`, and in how many of its periods it had used it up. */
export function fullnessOf(from: Sample, to: Sample, name: string, share: number): { readonly usedPercent: number; readonly fullPeriodsPercent: number } {
  const [before, after] = [from.used.get(name)!, to.used.get(name)!];
  return { usedPercent: percent((after.cpuS - before.cpuS) / ((to.atMs - from.atMs) / 1_000 * share)), fullPeriodsPercent: percent(((after.fullPeriods ?? 0) - (before.fullPeriods ?? 0)) / Math.max(1, (after.periods ?? 0) - (before.periods ?? 0))) };
}

/** The requests that each part of the server served, by its own counters: `matching AddWorkflowTask` and the like. */
export async function requests(): Promise<ReadonlyMap<string, number>> {
  const told = await fetch(`http://${process.env["TEMPORAL_METRICS"] ?? "127.0.0.1:9476"}/metrics`, { signal: AbortSignal.timeout(10_000) }).then((answer) => answer.text());
  const sums = new Map<string, number>();
  for (const line of told.split("\n")) {
    if (!/^(temporal_)?service_requests(_total)?\{/u.test(line)) continue;
    const of = (label: string): string => new RegExp(`${label}="([^"]*)"`, "u").exec(line)?.[1] ?? "?";
    const key = `${of("service_name")} ${of("operation")}`;
    sums.set(key, (sums.get(key) ?? 0) + Number(line.slice(line.lastIndexOf(" ") + 1)));
  }
  if (sums.size === 0) console.log(`READING the server counts no requests under the name expected; it has ${[...new Set(told.match(/^[a-z_]*(?:request|matching|poll)[a-z_]*/gmu) ?? [])].slice(0, 40).reduce((all, name) => `${all} ${name}`, "")}`);
  return sums;
}
/** So long a reading of the server's counts waits. */
const publishedMs = 2_000;
/**
 * What the server counted in `work` alone. It publishes its counts once a second (Temporal 1.31.2, common/metrics/config.go, the interval of
 * `tally.NewRootScope`), so without a wait at both ends the last second before `work` is counted in it and its own last second is not.
 */
export async function requestsDuring<T>(work: () => Promise<T>): Promise<{ readonly value: T; readonly before: ReadonlyMap<string, number>; readonly after: ReadonlyMap<string, number> }> {
  await sleep(publishedMs);
  const before = await requests();
  const value = await work();
  await sleep(publishedMs);
  return { value, before, after: await requests() };
}

/**
 * What Temporal refused for one of its limits, what it dropped for that, the Tasks that ran out of time and the locks it did not get, by its own
 * counters; and the milliseconds and the number of its writes of a Workflow, from which the time of one follows.
 */
export async function refusals(): Promise<ReadonlyMap<string, number>> {
  const told = await fetch(`http://${process.env["TEMPORAL_METRICS"] ?? "127.0.0.1:9476"}/metrics`, { signal: AbortSignal.timeout(10_000) }).then((answer) => answer.text(), () => "");
  if (told === "") return new Map([["the server's counters could not be read", Number.NaN]]);
  const sums = new Map<string, number>();
  for (const line of told.split("\n")) {
    const name = /^[A-Za-z_:]+/u.exec(line)?.[0];
    if (name === undefined || !/(service_errors_resource_exhausted|failed_workflow_tasks|start_to_close_timeout|schedule_to_start_timeout|acquire_lock_failed|workflow_(context_cleared|update_aborted|update_request_rate_limited))(_total)?$/u.test(name) &&
      !(/^(temporal_)?persistence_latency[a-z_]*_(sum|count)$/u.test(name) && line.includes('operation="UpdateWorkflowExecution"'))) continue;
    const labels = [...line.matchAll(/([a-z_]+)="([^"]*)"/gu)].filter(([, label]) => ["operation", "resource_exhausted_cause", "failure"].includes(label!)).map(([, , value]) => value!);
    const key = [name, ...labels].join(" ");
    sums.set(key, (sums.get(key) ?? 0) + Number(line.slice(line.lastIndexOf(" ") + 1)));
  }
  return sums;
}
export const grown = (from: ReadonlyMap<string, number>, to: ReadonlyMap<string, number>): Readonly<Record<string, number>> =>
  Object.fromEntries([...to].map(([key, value]) => [key, value - (from.get(key) ?? 0)] as const).filter(([, value]) => value !== 0));
