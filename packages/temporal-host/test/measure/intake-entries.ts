/** What the trials of version 7 share: facts that hold long jobs back, the Runs of a part, its senders as Workflows, and the ballast that fills a Worker. Never merged. */
import type { WorkflowHandle } from "@temporalio/client";

import { heardOf, sentOf, type Kept } from "./full-rows.ts";
import { World, output, reading, rounded, setting } from "./intake-world.ts";
import { gapsOf, runOf, type Gap, type Run } from "./task-rows.ts";
import { kindOf, sleep } from "./throughput-load.ts";
import { paid, publicationOf } from "./throughput-model.ts";
import { namespace, useOf } from "./throughput-parts.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { entriesSignal, partId, standingQuery, trialGoSignal, trialNumberSignal } = await load("intake") as typeof import("../../src/intake.ts");
const { intakeQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");
const { lookOf, populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const { worked } = await load("intake-trial-workflows") as typeof import("../../src/intake-trial-workflows.ts");
type PartArgs = import("../../src/intake.ts").PartArgs;
type FeedArgs = import("../../src/intake-trial-workflows.ts").FeedArgs;
export type Events = NonNullable<Awaited<ReturnType<WorkflowHandle["fetchHistory"]>>["events"]>;

export const resultLine = (what: string, told: unknown): void => { console.log(`RESULT ${what} ${typeof told === "string" ? told : JSON.stringify(told)}`); };
const faults: string[] = [];
/** A fact about the arrangement or the counting, without which no number of a long job means anything: only these hold the long jobs back. */
export function fact(what: string, value: number | null | undefined, isRight: (value: number) => boolean = (number) => number > 0): void {
  const right = typeof value === "number" && Number.isFinite(value) && isRight(value);
  if (!right) faults.push(`${what}: ${String(value)}`);
  reading(`FIRST FACT ${what}:`, `${String(value)} ${right ? "as it must be" : "WRONG"}`);
}
/** Tries a small round and says by `whole_<name>` whether the long jobs that need it may run. */
export async function proves(name: string, what: string, round: () => Promise<void>): Promise<void> {
  await round().catch((error: unknown) => { faults.push(`FAILED ${kindOf(error)}`); });
  resultLine(`${what}:`, faults.length === 0 ? "WHOLE" : `NOT WHOLE, WHAT WAITS FOR IT DOES NOT RUN: ${JSON.stringify(faults)}`);
  output(`whole_${name}`, String(faults.length === 0));
}
export async function until(seconds: number, reached: () => Promise<boolean>, everyMs = 300): Promise<boolean> {
  for (const end = Date.now() + seconds * 1_000; Date.now() < end; await sleep(everyMs)) if (await reached().catch(() => false)) return true;
  return false;
}
/** At most `places` at a time, in order. */
export async function each<T, R>(items: readonly T[], places: number, work: (item: T, at: number) => Promise<R>): Promise<R[]> {
  const results: R[] = [];
  let next = 0;
  await Promise.all(Array.from({ length: Math.min(places, items.length) }, async () => { for (let at = next++; at < items.length; at = next++) results[at] = await work(items[at]!, at); }));
  return results;
}
export const eventsOf = async (world: World, workflowId: string, runId?: string): Promise<Events> => (await world.client.workflow.getHandle(workflowId, runId).fetchHistory()).events ?? [];

/** All Runs of a chain from its first on, and the time between its completed Tasks up to now, a standstill that still lasts included. */
export async function readNow(world: World, workflowId: string): Promise<{ readonly runs: readonly Run[]; readonly gaps: readonly Gap[] }> {
  const { raw: { pendingWorkflowTask: task, workflowExecutionInfo: info } } = await world.client.workflow.getHandle(workflowId).describe();
  const read = { atMs: Date.now(), attempt: task?.attempt ?? 0 };
  const runs: Run[] = [];
  for (let runId: string | null = info?.firstRunId ?? ""; runId !== null;) {
    const events: Events = await eventsOf(world, workflowId, runId);
    runs.push(runOf(runId, events));
    runId = events.at(-1)?.workflowExecutionContinuedAsNewEventAttributes?.newExecutionRunId ?? null;
  }
  return { runs, gaps: gapsOf(runs, read) };
}

/** The limits with which a Worker's own parts begin, but that none divides by its rate. */
export const partLimits = { most: 700, rest: 500, perSecond: 1_000, runEvents: 250, carries: true, bytesAnEvent: 1_200, settleMs: 1_000 } as const;
export const beginOf = (): PartArgs => ({ limits: partLimits, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 });

/** One part to which entries come and go at a steady rate from Workflows on the instances' Worker; who hears the words is served by nobody, so that hearing costs no Worker time. */
export class Entries {
  readonly id: string;
  readonly perSecond: number;
  readonly #world: World;
  readonly #name: string;
  readonly #senders: number;
  constructor(world: World, perSecond: number, senders = 60) {
    [this.#world, this.#name, this.perSecond, this.#senders] = [world, `${paid}-busy`, perSecond, senders];
    this.id = partId(world.name, this.#name);
    if (this.id === partId(world.name, paid)) throw new Error("the busy part is the one of the Messages");
  }
  #ids(what: string): string[] { return Array.from({ length: this.#senders }, (_, at) => `${what}-${this.#world.name}-${String(at)}`); }

  /** The part begins as the Activity of an instance begins it. About two rounds of entries are held all the time. */
  async begin(): Promise<void> {
    const { workflow } = this.#world.client;
    await each(this.#ids("hears"), 10, async (workflowId) => { await workflow.start("runTrialReceiver", { workflowId, taskQueue: `nobody-${this.#world.name}` }); });
    await workflow.start("runIntakePart", { workflowId: this.id, taskQueue: intakeQueue(this.#world.name), args: [beginOf()] });
    const beginsMs = Date.now() + 5_000;
    await each(this.#ids("feeds"), 10, async (workflowId, first) => {
      const args: FeedArgs = { part: this.id, name: this.#name, listener: `hears-${this.#world.name}-${String(first)}`, first, of: this.#senders, perSecond: this.perSecond, beginsMs, keeps: 2 };
      await workflow.start("runTrialFeeds", { workflowId, taskQueue: this.#world.name, args: [args] });
    });
  }

  /** Ends the senders, waits for the last words, and reads who said and heard what. */
  async end(): Promise<Kept & { readonly putMs: ReadonlyMap<number, number>; readonly heard: ReadonlyMap<number, number>; readonly givenUp: number }> {
    const { workflow } = this.#world.client;
    const senders = this.#ids("feeds");
    await each(senders, 10, async (id) => { await workflow.getHandle(id).signal(trialGoSignal); });
    await Promise.race([Promise.all(senders.map(async (id) => await workflow.getHandle(id).result())), sleep(90_000).then(() => { throw new Error("the senders do not come to their end within 90 s"); })]);
    await sleep(10_000);
    const putMs = new Map<number, number>();
    const [back, instances] = [new Set<string>(), new Set<string>()];
    let givenUp = 0;
    for (const sent of await each(senders, 8, async (id) => sentOf(await eventsOf(this.#world, id)))) {
      for (const [put, ms] of sent.putMs) putMs.set(put, ms);
      for (const instance of sent.back) back.add(instance);
      for (const instance of sent.instances) instances.add(instance);
      givenUp += sent.givenUp;
    }
    const words = async (): Promise<ReadonlyMap<number, number>> => new Map((await each(this.#ids("hears"), 8, async (id) => [...heardOf(await eventsOf(this.#world, id))])).flat());
    let heard = await words();
    // A word that was not handed on is asked for again only by a real instance, after a minute (Must 5).
    if (heard.size < putMs.size) { await sleep(20_000); heard = await words(); }
    let holds: number | null = null;
    await until(60, async () => { holds = (await workflow.getHandle(this.id).query(standingQuery)).entries; return true; });
    return { putMs, heard, givenUp, wordless: [...putMs.keys()].filter((put) => !heard.has(put)).length, holds, shouldHold: [...instances].filter((instance) => !back.has(instance)).length };
  }
}

/** What a Message names as its receiver's variable; no healthy instance has it. */
export const orderOfSilent = (at: number): string => `silent-order-${String(at)}`;
export const silentId = (world: World, at: number): string => `silent-${String(at)}-${world.name}`;

/**
 * Instances that answer nothing; the time of a Task is an instance's. `hangs`: their Worker takes each Task and never answers, so a question waits until
 * the one who asks gives up. `throws`: the instances' own Worker runs a step that throws. It reports the first attempt alone and lets each later one run
 * out (`should_report` in Core's `managed_run.rs`), as every Worker of ours does.
 */
export async function silentOnes(world: World, count: number, isOver: () => boolean, by: "hangs" | "throws" = "hangs"): Promise<void> {
  const queue = `nobody-${world.name}`;
  for (let at = 0; at < count; at += 1) {
    const id = silentId(world, at);
    await world.client.workflow.start(by === "throws" ? "runTrialThrows" : "runTrialReceiver", { workflowId: id, taskQueue: by === "throws" ? world.name : queue, workflowTaskTimeout: "30s" });
    if (by === "throws") await world.client.workflow.getHandle(id).signal(trialNumberSignal, 1);
    const look = lookOf(populationPort.decodeCommand("publish", publicationOf("m", paid, orderOfSilent(at))).command);
    await world.client.workflow.getHandle(partId(world.name, paid)).signal(entriesSignal, { from: id, removals: [], puts: [{ id: 1, entry: { instance: id, life: 1, revision: 1, wait: "Waits 1 ", name: paid, key: `key-silent-${String(at)}`, vars: look?.vars ?? null } }] });
  }
  if (by === "hangs") void (async () => {
    while (!isOver()) await world.client.withDeadline(Date.now() + 65_000, () => world.client.workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: queue, kind: 1 }, identity: "a Worker that hangs" })).catch(() => sleep(1_000));
  })();
}

/** One piece of the ballast, in ms of a whole processor, and the pause behind it. */
const [pieceMs, pauseMs] = [40, 960];
/** So many rounds of `worked` take `pieceMs` on this machine. */
function roundsOfAPiece(): number {
  const tried = 4_000_000;
  const times = Array.from({ length: 9 }, () => { const from = performance.now(); if (worked(tried) < 0) throw new Error("never"); return performance.now() - from; });
  return Math.round(tried * pieceMs / times.sort((left, right) => left - right)[4]!);
}
/** Work in the thread in which the parts' Worker runs its Workflows, in pieces, as a rebuild of others would fill it. */
export class Ballast {
  readonly #world: World;
  readonly #rounds = roundsOfAPiece();
  readonly #ids: string[] = [];
  #begun = 0;
  constructor(world: World) { this.#world = world; }
  get count(): number { return this.#ids.length; }
  get rounds(): number { return this.#rounds; }
  async become(count: number): Promise<void> {
    const { workflow } = this.#world.client;
    while (this.#ids.length < count) {
      const workflowId = `fills-${this.#world.name}-${String(this.#begun += 1)}`;
      await workflow.start("runTrialFills", { workflowId, taskQueue: intakeQueue(this.#world.name), args: [{ rounds: this.#rounds, pauseMs }] });
      this.#ids.push(workflowId);
      // Not all at the same moment of each second.
      await sleep(70);
    }
    while (this.#ids.length > count) await workflow.getHandle(this.#ids.pop()!).signal(trialGoSignal);
  }

  /** Adds or takes away pieces until the last Worker was between `from` and `to` percent of a whole processor twice in a row without a change, and says what was read. */
  async until(from: number, to: number, seconds: number): Promise<readonly number[]> {
    const now = async (): Promise<number> => { const before = await this.#world.sample(); await sleep(15_000); return useOf(before, await this.#world.sample(), 1).workersOfTheirSharePercent.at(-1) ?? Number.NaN; };
    const read: number[] = [];
    for (const endMs = Date.now() + seconds * 1_000; Date.now() < endMs;) {
      const percent = await now();
      reading("the parts' Worker is being filled:", { pieces: this.count, percent: rounded(percent, 1) });
      if (percent >= from && percent <= to) { read.push(rounded(percent, 1)); if (read.length >= 2) return read.slice(-2); continue; }
      read.length = 0;
      const steps = ((from + to) / 2 - percent) / (pieceMs / 10 * 1.1);
      await this.become(Math.max(0, Math.min(40, this.count + (Math.abs(steps) < 1 ? Math.sign(steps) : Math.round(steps)))));
      await sleep(3_000);
    }
    return read;
  }
}

/** Runs the mode that the job names, and never fails it. */
export async function runs(modes: Readonly<Record<string, () => Promise<void>>>, mode: string, prepared: () => Promise<void>): Promise<never> {
  const chosen = modes[mode];
  if (chosen === undefined) throw new Error(`no such mode: ${mode}`);
  await prepared().then(chosen).catch((error: unknown) => { resultLine(`${mode} ${setting("ARM", "")}: FAILED`, error instanceof Error ? `${error.message} ${String(error.cause ?? "")}`.replaceAll("\n", " ").slice(0, 900) : String(error)); process.exitCode = 1; });
  process.exit();
}
