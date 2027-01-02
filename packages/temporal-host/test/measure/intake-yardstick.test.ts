/** PROBE, never merged: 300 and 600 instances a minute on one, two and four Workers that stand still, hang or meet a silent instance; limits in INTAKE-12-YARDSTICK.md. */
import assert from "node:assert/strict";
import { AsyncLocalStorage } from "node:async_hooks";
import { test, type TestContext } from "node:test";

import { Context } from "@temporalio/activity";

import type { CommandArgs, CommandOutcome, DeliverMessage, EntriesMessage, HeldEntry, WordMessage } from "../../src/intake.ts";
import { overQueryService } from "../fixtures/query-service.ts";
import { TemporalStandIn, condition, defineQuery, defineSignal, getExternalWorkflowHandle, inOrder, setHandler, sleep, workflowInfo } from "../temporal-stand-in.ts";
import { HeldSteps } from "./held-steps.ts";
import { keyOf, keyedPublicationOf } from "./throughput-model.ts";

Object.assign(process.env, { INTAKE_PER_SECOND: "100000" });
const load = (module: string, copy = ""): Promise<unknown> => import(new URL(`../../dist/${module}.js${copy}`, import.meta.url).href);
const workflows = await load("intake-workflows") as typeof import("../../src/intake-workflows.ts");
const { partId, commandWorkflowId } = await load("intake") as typeof import("../../src/intake.ts");
const { intakeQueue, roomQueue, searchQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");
const { acceptMessage } = await load("intake-client") as typeof import("../../src/intake-client.ts");
const { intakePlaces } = await load("worker") as typeof import("../../src/worker.ts");

const [beganMs, aheadS, stickyMs, rebuildTurns, grabbed] = [1_800_000_000_000, 60, 10_000, Number(process.env["REBUILD"] ?? 4), 5];
/** Turns of one instance in the way of version 9, as `need places` reads them; 145 ms for all of them together. */
const turnMs = 145 / Number(process.env["TURNS"] ?? 25);
/**
 * With PRICES=K each kind has the price that the trial K measured, in ms of a Worker's processor, the middle of its two machines: INTAKE-11-COSTS.md, "the second run".
 * A key was not measured and counts as a command. The steps of an instance that have nothing to do with its Message carry what is left of the 140 ms of a whole one (U 3).
 */
const prices = process.env["PRICES"] === "K" ? { task: { instance: 3.8, rival: 3.8, silent: 3.8, part: 3.3, command: 3, key: 3, room: 7.5 } as Readonly<Record<string, number>>, question: 3,
  rebuild: { instance: 23, rival: 23, silent: 23, part: 36 } as Readonly<Record<string, number>>, rebuildOther: 9, ownStep: Number(process.env["OWN_STEP"] ?? 0) } : null;
/** After so many Events a part begins anew; the trials on the server have 250. */
const runEvents = Number(process.env["RUN_EVENTS"] ?? 2_000);
/** Instances whose next Task is such a step. */
const ownSteps = new Set<string>();
/** Instances whose next Task asks a local Activity, as the step does that sends its entries (`workflow-host.ts`, `wayTo`). */
const asksHere = new Set<string>();
/** Steps of an instance before its entry and after its Message that have nothing to do with the Message; the small one of trial K has three and one, five and three with the others. */
const [stepsBefore, stepsAfter] = [Number(process.env["BEFORE"] ?? 5), Number(process.env["AFTER"] ?? 3)];
/** What one Worker uses at 300 a minute, in percent of itself: 140 ms for each instance with K's prices, 145 without. */
const usedAt300 = Number(process.env["USED_AT_300"] ?? (prices === null ? 72.5 : 70));
const rest = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });
type Handler = (...args: unknown[]) => Promise<unknown>;
type Silent = "fails" | "blocks";

interface Course {
  readonly way: "places" | "left" | "listen";
  readonly workers: number;
  readonly perSecond: number;
  /** These stand still from second 30 to `backS`, without it for good. */
  readonly stand?: readonly number[]; readonly backS?: number;
  readonly silent?: Silent;
  /** So many Messages come to the silent one, a second apart; otherwise one every ten seconds. */
  readonly toSilent?: number;
  /** One more Worker begins at this second. */
  readonly joinsS?: number;
  /** So many more instances wait with the key of each Message and do not accept it; in every `each`-th Message alone. */
  readonly rivals?: number; readonly each?: number;
  /** Instead of the measured length of a turn. */
  readonly turnMs?: number;
  /** With K's prices: all of them so many times. */
  readonly scale?: number;
  readonly sendS?: number; readonly endS?: number;
}
const isSilent = (id: string): boolean => id === "silent-0";
const kindOf = (id: string): string => /^(?:intake-)?([a-z]+)/u.exec(id)?.[1] ?? id;
const nobody = new Promise<void>(() => undefined);

interface Item { readonly of: string; readonly atMs: number; readonly isTask: boolean; isLeft: boolean; readonly go: () => void; sinceMs: number }
/** The Workers, each with the Tasks of its own Workflows, and the queue from which all take. */
class Farm {
  readonly tasks: Record<string, number> = {};
  readonly questions: Record<string, number> = {};
  readonly counts = { dropped: 0, forNobody: 0, moved: 0, rebuilt: 0, blockedMs: 0 };
  readonly usedMs: number[];
  done = 0;
  readonly attempts = new Map<string, number>();
  readonly #homes = new Map<string, number>();
  readonly #sticky: Item[][];
  readonly #common: Item[] = [];
  readonly #isBusy: boolean[];
  readonly #sweeps: boolean[];
  readonly #prefersOwn: boolean[];
  #next = 0;
  #taken = 0;
  readonly #course: Course;
  readonly #nowMs: () => number;
  constructor(course: Course, nowMs: () => number) {
    [this.#course, this.#nowMs] = [course, nowMs];
    const all = course.workers + (course.joinsS === undefined ? 0 : 1);
    [this.usedMs, this.#sticky, this.#isBusy, this.#sweeps, this.#prefersOwn] = [Array.from({ length: all }, () => 0), Array.from({ length: all }, () => []), Array.from({ length: all }, () => false), Array.from({ length: all }, () => false), Array.from({ length: all }, () => true)];
  }
  get all(): number { return this.usedMs.length; }
  isThere(p: number): boolean { return p < this.#course.workers || this.#nowMs() >= this.#course.joinsS! * 1_000; }
  /** For how long it has stood still; `null` while it works. */
  stoodMs(p: number): number | null {
    const now = this.#nowMs();
    return this.#course.stand?.includes(p) === true && now >= 30_000 && now < (this.#course.backS ?? Infinity) * 1_000 ? now - 30_000 : null;
  }
  async awake(p: number): Promise<void> { if (this.stoodMs(p) !== null) await (this.#course.backS === undefined ? nobody : rest(this.#course.backS * 1_000 - this.#nowMs())); }
  turn(of: string, isTask: boolean, left?: AbortSignal): Promise<void> {
    return new Promise((go) => {
      const one: Item = { of, atMs: this.#nowMs(), isTask, isLeft: false, go, sinceMs: this.#nowMs() };
      left?.addEventListener("abort", () => { one.isLeft = true; });
      this.#comes(one);
    });
  }
  #comes(one: Item): void {
    const home = this.#homes.get(one.of);
    if (home === undefined || (this.stoodMs(home) ?? 0) > stickyMs) { this.#forAll(one); return; }
    this.#sticky[home]!.push(one);
    void this.#sweep(home);
    void this.#work(home);
  }
  #forAll(one: Item): void {
    // One that stands still had asked for work just before, and gets it.
    if (one.isTask && this.#taken < grabbed && this.usedMs.some((_, p) => (this.stoodMs(p) ?? Infinity) < stickyMs)) {
      this.#taken += 1;
      void rest(stickyMs).then(() => { this.#common.push(one); this.#wakes(); });
      return;
    }
    this.#common.push(one);
    this.#wakes();
  }
  #wakes(): void { this.#next += 1; for (let at = 0; at < this.all; at += 1) void this.#work((this.#next + at) % this.all); }
  /** What nobody took from a Worker's own queue for ten seconds goes to all. */
  async #sweep(p: number): Promise<void> {
    if (this.#sweeps[p] === true) return;
    this.#sweeps[p] = true;
    for (const own = this.#sticky[p]!; own.length > 0;) {
      const leftMs = own[0]!.sinceMs + stickyMs - this.#nowMs();
      if (leftMs > 0) { await rest(leftMs); continue; }
      this.counts.moved += 1;
      this.#common.push(own.shift()!);
      this.#wakes();
    }
    this.#sweeps[p] = false;
  }
  async #work(p: number): Promise<void> {
    if (this.#isBusy[p] === true || !this.isThere(p)) return;
    this.#isBusy[p] = true;
    for (let owedMs = 0; ;) {
      await this.awake(p);
      const own = this.#sticky[p]!;
      const from = own.length > 0 && (this.#prefersOwn[p] === true || this.#common.length === 0) ? own : this.#common;
      this.#prefersOwn[p] = from !== own;
      const one = from.shift();
      if (one === undefined) break;
      if (!one.isTask && this.#nowMs() - one.atMs > 10_000) { this.counts.dropped += 1; continue; }
      const fails = isSilent(one.of) && one.isTask && this.#nowMs() > -1_000;
      const home = this.#homes.get(one.of);
      const isRebuilt = (home !== undefined && home !== p) || (this.attempts.get(one.of) ?? 0) > 0;
      if (isRebuilt) this.counts.rebuilt += 1;
      let ms = (isRebuilt ? 1 + rebuildTurns : 1) * (this.#course.turnMs ?? turnMs);
      if (prices !== null) {
        const kind = kindOf(one.of);
        ms = ((one.isTask ? prices.task[kind] ?? 3 : prices.question) + (isRebuilt ? prices.rebuild[kind] ?? prices.rebuildOther : 0) + (one.isTask && ownSteps.delete(one.of) ? prices.ownStep : 0)) * (this.#course.scale ?? 1);
      }
      if (fails && this.#course.silent === "blocks") { ms = 5_000; this.counts.blockedMs += ms; }
      // The stand-in's clock has no less than a millisecond.
      owedMs += ms;
      const whole = Math.floor(owedMs);
      if (whole >= 1) { owedMs -= whole; this.usedMs[p]! += whole; await rest(whole); }
      this.done += 1;
      const by = one.isTask ? this.tasks : this.questions;
      by[kindOf(one.of)] = (by[kindOf(one.of)] ?? 0) + 1;
      if (one.isLeft) this.counts.forNobody += 1;
      if (fails) {
        const attempt = (this.attempts.get(one.of) ?? 0) + 1;
        this.attempts.set(one.of, attempt);
        this.#homes.delete(one.of);
        void rest(attempt < 3 ? 1 : Math.min(600_000, 5_000 * 2 ** (attempt - 3))).then(() => { one.sinceMs = this.#nowMs(); this.#forAll(one); });
        continue;
      }
      this.#homes.set(one.of, p);
      one.go();
    }
    this.#isBusy[p] = false;
  }
}

/** Each Activity goes to a Worker with a free place, and to one that stands still as long as that one had asked. */
class Places {
  readonly #farm: Farm | HeldSteps;
  readonly #free = new Map<string, number[]>();
  readonly #lines = new Map<string, ((p: number) => void)[]>();
  readonly #grabs = new Map<string, number>();
  #next = 0;
  constructor(farm: Farm | HeldSteps) { this.#farm = farm; }
  async run(queue: string, work: (p: number) => Promise<unknown>): Promise<unknown> {
    if (!this.#free.has(queue)) { this.#free.set(queue, Array.from({ length: this.#farm.all }, () => queue === searchQueue("q") ? intakePlaces.searches : queue === roomQueue(intakeQueue("q")) ? intakePlaces.rooms : 100)); this.#lines.set(queue, []); }
    const [free, line] = [this.#free.get(queue)!, this.#lines.get(queue)!];
    this.#next += 1;
    const order = free.map((_, at) => (this.#next + at) % free.length).filter((p) => free[p]! > 0 && this.#farm.isThere(p));
    let p = order.find((at) => {
      if (this.#farm.stoodMs(at) === null) return true;
      const grabs = this.#grabs.get(`${queue} ${String(at)}`) ?? 0;
      if (grabs < grabbed) this.#grabs.set(`${queue} ${String(at)}`, grabs + 1);
      return grabs < grabbed;
    });
    if (p === undefined) { for (const at of order) void this.#farm.awake(at).then(() => { if (free[at]! > 0 && line.length > 0) { free[at]! -= 1; line.shift()!(at); } }); p = await new Promise<number>((begin) => { line.push(begin); }); } else free[p]! -= 1;
    const own = p;
    const done = work(own).finally(() => { const next = line.shift(); if (next === undefined) free[own]! += 1; else next(own); });
    done.catch(() => undefined);
    return await Promise.race([done, rest(60_000).then(() => { throw new Error("activity StartToClose timeout"); })]);
  }
}

const given = new AsyncLocalStorage<{ readonly untilMs?: number; readonly left?: AbortSignal }>();
const connection = {
  withDeadline: async (until: number, call: () => Promise<unknown>) => await given.run({ ...given.getStore(), untilMs: until }, call),
  withAbortSignal: async (left: AbortSignal, call: () => Promise<unknown>) => await given.run({ ...given.getStore(), left }, call),
};

async function course(context: TestContext, name: string, its: Course) {
  const { way, perSecond, workers, silent, backS, sendS = 240, endS = 300 } = its;
  Object.assign(process.env, { INTAKE_BY: way === "left" ? "word" : way === "listen" ? "listen" : "", INTAKE_LEAVES: way === "places" ? "" : "1" });
  if (way === "places") Reflect.deleteProperty(process.env, "INTAKE_BY");
  const names = Array.from({ length: 20 }, (_, at) => `Payment ${String(at)}`);
  context.mock.method(console, "log", () => undefined);
  let temporal: TemporalStandIn;
  const nowMs = (): number => temporal.now - beganMs;
  const plain = new Farm(its, nowMs);
  // HELD=1: steps that hold places and have a time of their own; it needs the prices of PRICES=K.
  const farm = process.env["HELD"] !== "1" ? plain : new HeldSteps({ nowMs, stoodMs: (p) => plain.stoodMs(p), awake: (p) => plain.awake(p), isThere: (p) => plain.isThere(p),
    price: (of, isTask) => {
      const [kind, scale] = [kindOf(of), its.scale ?? Number(process.env["SCALE"] ?? 1)];
      return { stepMs: ((isTask ? prices!.task[kind] ?? 3 : prices!.question) + (isTask && ownSteps.delete(of) ? prices!.ownStep : 0)) * scale, rebuildMs: (prices!.rebuild[kind] ?? prices!.rebuildOther) * scale, activations: isTask && asksHere.delete(of) ? 2 : 1 };
    },
    comes: (of) => {
      const run = (temporal as unknown as { readonly executions: ReadonlyMap<string, readonly { readonly jobs: readonly unknown[]; readonly info: { readonly runId: string } }[]> }).executions.get(of)?.at(-1);
      return { waiting: run?.jobs.length ?? 0, runId: run?.info.runId ?? "" };
    } }, plain.all);
  /** Since when Temporal shows a Workflow Task that nobody did. */
  const owed = new Map<string, number>();
  const taken = new Map<string, number>();
  const endedAt: number[] = [];
  const closedMs = new Map<string, number>();
  /** The client of the Worker `p`: it does nothing while that one stands still. */
  const clientOf = (p: number) => {
    const workflow = overQueryService({ getHandle: (id: string) => ({
      signal: async (...args: unknown[]) => { await farm.awake(p); await (temporal.client().workflow.getHandle(id).signal as Handler)(...args); },
      describe: async () => {
        await farm.awake(p);
        const at = owed.get(id);
        const status = temporal.run(id)?.status;
        return { status: { code: status === undefined || status === "RUNNING" ? 1 : 2 }, raw: { pendingWorkflowTask: at === undefined ? null : { state: 1, attempt: (farm.attempts.get(id) ?? 0) + 1, scheduledTime: { seconds: Math.floor((beganMs + at) / 1_000), nanos: (beganMs + at) % 1_000 * 1e6 } } } };
      },
    }) }, async ({ workflowId, name: query, args }) => {
      await farm.awake(p);
      const { untilMs = Infinity, left } = given.getStore() ?? {};
      const gone = new AbortController();
      try {
        // Temporal holds a question back while a step is owed that fails.
        const won = await Promise.race([farm.attempts.has(workflowId) ? nobody : farm.turn(workflowId, false, gone.signal), rest(Math.max(0, untilMs - Date.now())).then(() => "deadline"),
          new Promise<string>((resolve) => { left?.addEventListener("abort", () => { resolve("left"); }); })]);
        await farm.awake(p);
        if (typeof won === "string") throw Object.assign(new Error(won), { code: 4 });
        return { answered: temporal.peek(workflowId, query, ...args) };
      } finally { gone.abort(); }
    });
    Object.assign((workflow as unknown as { readonly connection: object }).connection, connection);
    return { workflow, get workflowService(): unknown { return (temporal.client() as unknown as { readonly workflowService: unknown }).workflowService; }, options: { namespace: "default" } } as never;
  };
  const own = await Promise.all(farm.usedMs.map(async (_, p) => {
    const intake = await load("intake-activities", `?${name}-${String(p)}`) as typeof import("../../src/intake-activities.ts");
    const base = intake.createIntakeActivities(undefined, true);
    return { ...intake.createIntakeLocalActivities(), ...intake.createRoomLocalActivities(), ...intake.createIntakeActivities(clientOf(p), true, undefined, (async (_client: unknown, id: string) => isSilent(id) ? "silent" : "waits") as never),
      openPart: base.openPart, askForTurn: base.askForTurn, enterRoom: base.enterRoom } as unknown as Readonly<Record<string, Handler>>;
  }));
  const places = new Places(farm);
  const activities = Object.fromEntries(Object.keys(own[0]!).map((id) => [id, async (...args: unknown[]) => { const { taskQueue } = Context.current().info; return await places.run(taskQueue, async (p) => { await farm.awake(p); return await own[p]![id]!(...args); }); }]));

  /** An instance: five steps, one wait that stores its entry, the Message that is meant for it, three steps, its end. */
  const runInstance = async ({ of, key, accepts }: { readonly of: string; readonly key: string; readonly accepts: boolean }): Promise<void> => {
    const { workflowId } = workflowInfo();
    const entry = { instance: workflowId, life: 1, revision: 1, wait: "W 1 ", name: of, key, vars: [["orderId", 1]] } as unknown as HeldEntry;
    const part = partId(name, of);
    let [isOpen, isStored, isTaken] = [false, false, false];
    const standing = () => ({ kind: "waits", life: 1, revision: 1, waits: isTaken ? [] : [["W 1 ", 1]], accepts: isTaken || !accepts ? [] : [["W 1 ", { processInstanceId: workflowId, elementId: "W", activation: 1 }, { name: of }]] });
    const takes = (): void => { assert.ok(!isTaken); isTaken = true; taken.set(workflowId, (taken.get(workflowId) ?? 0) + 1); };
    const tell = async (to: string, signal: string, ...args: unknown[]): Promise<void> => { await getExternalWorkflowHandle(to).signal(defineSignal(signal) as never, ...args as never[]).catch(() => undefined); };
    setHandler(defineQuery("intakeAskTogether") as never, ((asks: readonly unknown[]) => asks.map(() => isOpen && !isStored ? { kind: "again" } : standing())) as never);
    setHandler(defineSignal("intakeStored") as never, (() => { isStored = true; }) as never);
    setHandler(defineSignal<[DeliverMessage]>("intakeDeliver") as never, (async ({ command }: DeliverMessage) => { const isFirst = !isTaken && accepts; if (isFirst) takes(); await tell(command, "intakeAnswer", { kind: isFirst ? "committed" : "skipped" }); }) as never);
    setHandler(defineSignal<[WordMessage]>("intakeWord") as never, (async ({ from, id, take }: WordMessage) => {
      const isLate = take !== undefined && Date.now() > take.untilMs;
      const isMine = take !== undefined && !isLate && !isTaken && accepts;
      if (isMine) takes();
      await tell(from, "intakeWordAnswer", id, isLate ? { kind: "late" } : isMine ? { kind: "taken", answer: { kind: "committed" } } : standing());
    }) as never);
    setHandler(defineSignal<[string]>("intakeSummon") as never, (async (room: string) => { await tell(room, "intakeCanAnswer"); }) as never);
    for (let step = 0; step < stepsBefore; step += 1) { ownSteps.add(workflowId); if (step === stepsBefore - 1) asksHere.add(workflowId); await sleep(10); }
    isOpen = true;
    await getExternalWorkflowHandle(part).signal(defineSignal("intakeEntries") as never, { from: workflowId, puts: [{ id: 1, entry }], removals: [] } satisfies EntriesMessage as never);
    await condition(() => isTaken);
    const { vars: _, ...removed } = entry;
    await getExternalWorkflowHandle(part).signal(defineSignal("intakeEntries") as never, { from: workflowId, puts: [], removals: [{ ...removed, revision: 2 }] } satisfies EntriesMessage as never);
    for (let step = 0; step < stepsAfter; step += 1) { ownSteps.add(workflowId); await sleep(10); }
    endedAt.push(Date.now() - beganMs);
  };
  temporal = new TemporalStandIn({ now: beganMs - aheadS * 1_000, scheduler: inOrder,
    turnOf: async (id) => { owed.set(id, nowMs()); await farm.turn(id, true); owed.delete(id); },
    workflows: { ...Object.fromEntries(Object.entries(workflows).filter(([type]) => type.startsWith("runIntake"))), runInstance,
      // Its own clock: who asks for the result hears it later.
      runIntakeCommand: async (args: CommandArgs) => { const outcome = await workflows.runIntakeCommand(args); closedMs.set(workflowInfo().workflowId, Date.now() - beganMs); return outcome; } } as never, activities: activities as never });
  const until = async (ms: number): Promise<void> => {
    if (ms <= nowMs()) return;
    void temporal.as("a clock", () => rest(ms - nowMs()));
    await temporal.settle(() => nowMs() >= ms, { patient: true, limit: 9_000_000 });
  };
  const nameOf = (at: number): string => names[at % names.length]!;
  const start = (type: string, workflowId: string, args: unknown): void => { void temporal.as("a client", async () => { await temporal.client().workflow.start(type, { workflowId, taskQueue: "q", args: [args] as never }); }); };
  for (const part of new Set(names.map((of) => partId(name, of)))) start("runIntakePart", part, { limits: { most: 700, rest: 500, perSecond: 100_000, runEvents, carries: true, ...runEvents === 250 ? { bytesAnEvent: 1_200, settleMs: 1_000 } : {} }, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 });
  const told: { readonly id: string; readonly isSilent: boolean; readonly fromMs: number; endedMs: number; outcome: CommandOutcome | null }[] = [];
  const begins = (id: string, at: number): void => {
    start("runInstance", id, { of: nameOf(at), key: keyOf(id), accepts: true });
    if (at % (its.each ?? 1) === 0 && !isSilent(id)) for (let rival = 1; rival <= (its.rivals ?? 0); rival += 1) start("runInstance", `rival-${String(rival)}-${id}`, { of: nameOf(at), key: keyOf(id), accepts: false });
  };
  const send = (id: string, to: string, at: number): void => {
    const mine = { id: commandWorkflowId(name, id), isSilent: isSilent(to), fromMs: nowMs(), endedMs: Infinity, outcome: null as CommandOutcome | null };
    told.push(mine);
    void temporal.as("a client", async () => {
      await acceptMessage(temporal.client(), name, "q", keyedPublicationOf(id, nameOf(at), keyOf(to)), true);
      const workflowId = commandWorkflowId(name, id);
      const outcome = await temporal.client().workflow.getHandle(workflowId).result() as CommandOutcome;
      [mine.outcome, mine.endedMs] = [outcome, closedMs.get(workflowId) ?? nowMs()];
    });
  };
  const open: Record<string, number> = {};
  const usedAt: Record<string, readonly number[]> = {};
  const openNow = (): number => told.filter((one) => one.outcome === null && !one.isSilent && !closedMs.has(one.id)).length;
  let [old, atZero, curedS] = [-1, 0, null as number | null];
  const marks = [0, 29, 50, 110, 170, 230, 290].filter((s) => s <= endS);
  const mark = async (toS: number): Promise<void> => {
    while (marks[0] !== undefined && marks[0] <= toS) {
      const s = marks.shift()!;
      await until(s * 1_000);
      if (s === 0) atZero = farm.done;
      [open[s], usedAt[s]] = [openNow(), [...farm.usedMs]];
      if (s === 29) open["ms for an instance"] = Math.round((farm.usedMs.reduce((sum, ms) => sum + ms, 0) - usedAt[0]!.reduce((sum, ms) => sum + ms, 0)) / 29 / perSecond * 10) / 10;
      if (s === 29) open["turns for an instance"] = Math.round((farm.done - atZero) / 29 / perSecond * 100) / 100;
      if (s === 170) old = told.filter((one) => one.outcome === null && !one.isSilent && one.fromMs < (backS ?? 50) * 1_000).length;
    }
  };
  if (silent !== undefined) { await until(-aheadS * 1_000 + 500); begins("silent-0", 0); }
  for (let at = -aheadS * perSecond; at < endS * perSecond; at += 1) {
    const s = at / perSecond;
    await mark(s - 0.001);
    await until(s * 1_000);
    if (s < sendS) begins(`instance-${String(at + aheadS * perSecond)}`, at + aheadS * perSecond);
    if (s >= 0 && s < sendS) send(`m-${String(at)}`, `instance-${String(at)}`, at);
    if (silent !== undefined && s >= 30 && s < (its.toSilent === undefined ? sendS : 30 + its.toSilent) && s % (its.toSilent === undefined ? 10 : 1) === 0) send(`to-silent-${String(at)}`, "silent-0", 0);
    if (curedS === null && its.joinsS !== undefined && s > its.joinsS && openNow() <= open[29]! + 5) curedS = s;
  }
  await mark(endS);
  context.mock.restoreAll();
  const healthy = (fromS: number, toS: number): readonly number[] => told.filter((one) => !one.isSilent && one.fromMs >= fromS * 1_000 && one.fromMs < toS * 1_000).map(({ endedMs, fromMs }) => endedMs - fromMs).sort((left, right) => left - right);
  const share = (all: readonly number[], of: number): number | string => { const ms = all[Math.max(0, Math.ceil(of * all.length) - 1)] ?? NaN; return Number.isFinite(ms) ? ms : "open"; };
  const kinds: Record<string, number> = {};
  for (const one of told) { const kind = `${one.isSilent ? "silent " : ""}${one.outcome === null ? "open" : one.outcome.code ?? one.outcome.kind}`; kinds[kind] = (kinds[kind] ?? 0) + 1; }
  const percent = (from: number, to: number): readonly number[] => usedAt[to] === undefined ? [] : usedAt[to].map((ms, p) => Math.round((ms - usedAt[from]![p]!) / (to - from) / 10));
  const finished = endedAt.filter((ms) => ms >= 110_000 && ms < 230_000).length / 2;
  const falls = [110, 170, 230].every((s) => open[s]! <= open[29]! + 5 || open[s]! < open[s - 60]!);
  const result = { way, workers, perMinute: perSecond * 60, line1: falls, line2: old === 0, line3: finished >= 0.95 * perSecond * 60, open, old, finishedAMinute: finished, usePercent: { before: percent(0, 29), to110: percent(50, 110), to170: percent(110, 170), to230: percent(170, 230) },
    ms: { all: [share(healthy(0, sendS), 0.5), share(healthy(0, sendS), 0.95), share(healthy(0, sendS), 1)], from110: [share(healthy(110, 230), 0.5), share(healthy(110, 230), 0.95)] }, kinds, curedS, ...its.toSilent === undefined ? {} : { silentEndedS: told.filter((one) => one.isSilent).map(({ endedMs }) => Number.isFinite(endedMs) ? Math.round(endedMs / 1_000) : "open") }, tasks: farm.tasks, questions: farm.questions, ...farm.counts, attempts: farm.attempts.get("silent-0") ?? 0,
    twice: [...taken.values()].filter((count) => count > 1).length };
  context.diagnostic(`RESULT ${name} ${JSON.stringify(result)}`);
  if (farm instanceof HeldSteps) for (const thread of ["instances", "intake"] as const) context.diagnostic(`MINUTES ${thread} ${JSON.stringify(farm.minutesOf(0, thread))}`);
  assert.equal(result.twice, 0);
}

/** `listen` is B3 of INTAKE-9 with D 7: one question, then the question stored; the Message itself is never left before somebody accepts it. */
const ways = ["places", "left", "listen"] as const;
for (const way of ways) {
  test(`need ${way}`, async (context) => { await course(context, `need-${way}`, { way, workers: 1, perSecond: 5, turnMs: 1, scale: 0.1, sendS: 60, endS: 60 }); });
  for (const [perSecond, workers] of [[5, 1], [5, 2], [10, 2], [10, 3], [10, 4]] as const) {
    const all = Array.from({ length: workers }, (_, p) => p);
    const of = `${way} ${String(perSecond * 60)} on ${String(workers)}`;
    const cases: Readonly<Record<string, Partial<Course>>> = { whole: {}, "all stand": { stand: all, backS: 50 }, "one stands": { stand: [0], backS: 50 }, "one hangs": { stand: [0] }, "silent fails": { silent: "fails" }, "silent blocks": { silent: "blocks" } };
    for (const [what, more] of Object.entries(cases)) test(`${of}, ${what}`, async (context) => { await course(context, `${of}, ${what}`.replaceAll(/[ ,]+/gu, "-"), { way, workers, perSecond, ...more }); });
  }
  test(`${way} 300 on 1, three Messages in the line of a silent key`, async (context) => { await course(context, `line-${way}`, { way, workers: 1, perSecond: 5, silent: "fails", toSilent: 3, sendS: 60, endS: 2_400 }); });
  for (const each of [1, 10]) {
    const turns = Number(process.env[`TURNS_${String(each)}`] ?? 1);
    test(`need ${way}, two rivals in each ${String(each)}`, async (context) => { await course(context, `need-rivals-${way}-${String(each)}`, { way, workers: 1, perSecond: 5, turnMs: 1, scale: 0.1, rivals: 2, each, sendS: 60, endS: 60 }); });
    for (const use of [73, 90, 145]) test(`${way} at ${String(use)}, two rivals in each ${String(each)}`, async (context) => {
      await course(context, `rivals-${way}-${String(use)}-${String(each)}`, { way, workers: 1, perSecond: 5, rivals: 2, each, turnMs: use * 2 / turns, scale: use * 2 / turns, ...use < 100 ? { stand: [0], backS: 50 } : {} });
    });
  }
  for (const use of [50, 60, 70, 73, 75, 80, 85, 90, 110]) for (const joins of [true, false]) test(`${way} at ${String(use)}, ${joins ? "a second one joins" : "alone"}`, async (context) => {
    await course(context, `joins-${way}-${String(use)}-${joins ? "second" : "alone"}`, { way, workers: 1, perSecond: 5, stand: [0], backS: 50, ...joins ? { joinsS: 110 } : {}, turnMs: turnMs * use / 72.5, scale: use / usedAt300 });
  });
}
