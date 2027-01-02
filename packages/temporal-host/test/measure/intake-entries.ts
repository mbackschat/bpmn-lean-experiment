/** What the trials of version 7 share: facts that hold long jobs back, the Runs of a part, its senders as Workflows, and the ballast that fills a Worker. Never merged. */
import type { WorkflowHandle } from "@temporalio/client";

import { fillUntil, heardOf, heldRate, sentOf, type Kept } from "./full-rows.ts";
import { World, output, reading, rounded, setting } from "./intake-world.ts";
import { gapsOf, runOf, type Gap, type Run } from "./task-rows.ts";
import { kindOf, sleep } from "./throughput-load.ts";
import { paid, publicationOf } from "./throughput-model.ts";
import { busiest, namespace, threadsOf, useOf } from "./throughput-parts.ts";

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

/** One piece of the ballast, in ms of a whole processor. */
const pieceMs = 40;
/** So many rounds of `worked` take `pieceMs` on this machine. */
function roundsOfAPiece(): number {
  const tried = 4_000_000;
  const times = Array.from({ length: 9 }, () => { const from = performance.now(); if (worked(tried) < 0) throw new Error("never"); return performance.now() - from; });
  return Math.round(tried * pieceMs / times.sort((left, right) => left - right)[4]!);
}
/** What was read while the filling was held: the readings of 15 s each, and the pieces a second from the least to the most. */
export interface Held { readonly read: readonly number[]; readonly rates: readonly [least: number, most: number] }
/**
 * Work in the thread in which the parts' Worker runs its Workflows, in pieces, as a rebuild of others would fill it. A Signal brings each piece, evenly
 * spaced. Pieces that waited for a Timer of their own came later the fuller the Worker was, and with 40 of them it stood at 71 % (run 53251191758).
 * A piece that comes while the one before it waits at the same Workflow is dropped, so never more than twelve wait, half a second of work.
 */
export class Ballast {
  readonly #world: World;
  readonly #rounds = roundsOfAPiece();
  #ids: readonly string[] = [];
  #rate = 0;
  #isOver = false;
  sent = 0;
  unsent = 0;
  constructor(world: World) { this.#world = world; }
  get rounds(): number { return this.#rounds; }
  get ids(): readonly string[] { return this.#ids; }
  get rate(): number { return this.#rate; }

  async begin(): Promise<void> {
    const { workflow } = this.#world.client;
    this.#ids = await each(Array.from({ length: 12 }, (_, at) => `fills-${this.#world.name}-${String(at)}`), 6, async (workflowId) => { await workflow.start("runTrialFills", { workflowId, taskQueue: intakeQueue(this.#world.name), args: [{ rounds: this.#rounds }] }); return workflowId; });
    void (async () => {
      const under = new Set<Promise<void>>();
      for (let dueMs = Date.now(); !this.#isOver; await sleep(Math.max(0, dueMs - Date.now()))) {
        if (this.#rate === 0) { dueMs = Date.now() + 100; continue; }
        // What could not be sent in time is left out and not sent in a heap.
        dueMs = Math.max(dueMs, Date.now() - 200) + 1_000 / this.#rate;
        if (under.size >= 40) { this.unsent += 1; continue; }
        const one: Promise<void> = workflow.getHandle(this.#ids[this.sent % this.#ids.length]!).signal(trialNumberSignal, 1).catch(() => { this.unsent += 1; }).finally(() => { under.delete(one); });
        under.add(one);
        this.sent += 1;
      }
    })();
  }
  #set(rate: number): void { this.#rate = rate; }

  async #read(what: string): Promise<number> {
    const [before, threads] = [await this.#world.sample(), await threadsOf(this.#world.workers.names.at(-1)!)];
    await sleep(15_000);
    const use = useOf(before, await this.#world.sample(), 1);
    const percent = rounded(use.workersOfTheirSharePercent.at(-1) ?? Number.NaN, 1);
    reading(`the parts' Worker ${what}:`, { piecesASecond: rounded(this.#rate, 1), percent, heldBackS: use.parts.at(-1)?.heldBackS, busiestThreads: busiest(threads, await threadsOf(this.#world.workers.names.at(-1)!), 15), machinePercent: use.machinePercent });
    return percent;
  }
  /** Fills until the last Worker was in the window twice in a row without a change. */
  async fill(base: number, seconds: number): ReturnType<typeof fillUntil> {
    const endMs = Date.now() + seconds * 1_000;
    return await fillUntil({ read: async () => { await sleep(3_000); return await this.#read("is being filled"); }, set: (rate) => { this.#set(rate); } }, base, () => Date.now() + 18_000 > endMs);
  }
  /** Holds the Worker there until `isOver` says so. */
  async hold(isOver: () => boolean): Promise<Held> {
    const [proven, read, rates] = [this.#rate, [] as number[], [this.#rate]];
    while (!isOver()) {
      const percent = await this.#read("is held full");
      if (isOver()) break;
      read.push(percent);
      this.#set(heldRate(proven, this.#rate, percent));
      rates.push(this.#rate);
    }
    return { read, rates: [rounded(Math.min(...rates), 1), rounded(Math.max(...rates), 1)] };
  }
  /** No further piece comes. */
  rest(): void { this.#set(0); }
  async end(): Promise<void> {
    this.#isOver = true;
    await each(this.#ids, 6, async (id) => { await this.#world.client.workflow.getHandle(id).signal(trialGoSignal).catch(() => undefined); });
  }
}

/** Runs the mode that the job names, and never fails it. */
export async function runs(modes: Readonly<Record<string, () => Promise<void>>>, mode: string, prepared: () => Promise<void>): Promise<never> {
  const chosen = modes[mode];
  if (chosen === undefined) throw new Error(`no such mode: ${mode}`);
  await prepared().then(chosen).catch((error: unknown) => { resultLine(`${mode} ${setting("ARM", "")}: FAILED`, error instanceof Error ? `${error.message} ${String(error.cause ?? "")}`.replaceAll("\n", " ").slice(0, 900) : String(error)); process.exitCode = 1; });
  process.exit();
}
