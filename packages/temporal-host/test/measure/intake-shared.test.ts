/** PROBE, never merged: one Worker whose turns the instances, the parts, the commands and the rooms share; limits in INTAKE-10-SHARED.md. */
import assert from "node:assert/strict";
import { AsyncLocalStorage } from "node:async_hooks";
import { test, type TestContext } from "node:test";

import { Context } from "@temporalio/activity";

import type { CommandArgs, CommandOutcome, DeliverMessage, EntriesMessage, HeldEntry, WordMessage } from "../../src/intake.ts";
import { overQueryService } from "../fixtures/query-service.ts";
import { TemporalStandIn, condition, defineQuery, defineSignal, getExternalWorkflowHandle, inOrder, setHandler, workflowInfo } from "../temporal-stand-in.ts";
import { keyedPublicationOf, publicationOf } from "./throughput-model.ts";

Object.assign(process.env, { INTAKE_PER_SECOND: "100000" });
const load = (module: string, copy = ""): Promise<unknown> => import(new URL(`../../dist/${module}.js${copy}`, import.meta.url).href);
const workflows = await load("intake-workflows") as typeof import("../../src/intake-workflows.ts");
const { partId } = await load("intake") as typeof import("../../src/intake.ts");
const { populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const { roomQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");
const { intakePlaces } = await load("worker") as typeof import("../../src/worker.ts");

/** The first Message comes at second 0, the first wait a minute before. */
const [beganMs, aheadS] = [1_800_000_000_000, 60];
const rest = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });
type Handler = (...args: unknown[]) => Promise<unknown>;

interface Course {
  /** Turns a second of the one Worker. */
  readonly turns: number;
  readonly leaves: boolean;
  /** Version 9 as built, in place of stored words. */
  readonly places?: true;
  readonly stands?: readonly [fromS: number, toS: number];
  readonly candidates: number;
  readonly perSecond: number; readonly sendS: number; readonly endS: number;
  /** So many instances whose step never ends, each met by one Message, ten a second. */
  readonly silent?: number;
  /** The silent ones are met by a key as well; otherwise by a variable, for which every entry with a key alone has to be asked. */
  readonly byKey?: true;
  /** The Message names, 20 without it. With more names than places the looks of one process stand in each other's way. */
  readonly names?: number;
}
const isSilent = (id: string): boolean => id.startsWith("silent");
const kindOf = (id: string): string => /^(?:intake-)?([a-z]+)/u.exec(id)?.[1] ?? id;

/** One line for all. The server has dropped a question older than ten seconds; a Workflow Task stays. */
class OneWorker {
  readonly tasks: Record<string, number> = {};
  readonly questions: Record<string, number> = {};
  readonly counts = { dropped: 0, forNobody: 0 };
  done = 0;
  readonly #line: { readonly of: string; readonly atMs: number; readonly isTask: boolean; isLeft: boolean; readonly go: () => void }[] = [];
  #runs = false;
  readonly #course: Course;
  readonly #nowMs: () => number;
  constructor(course: Course, nowMs: () => number) { [this.#course, this.#nowMs] = [course, nowMs]; }
  turn(of: string, isTask: boolean, left?: AbortSignal): Promise<void> {
    return new Promise((go) => {
      const one = { of, atMs: this.#nowMs(), isTask, isLeft: false, go };
      left?.addEventListener("abort", () => { one.isLeft = true; });
      this.#line.push(one);
      if (!this.#runs) void this.#work();
    });
  }
  async awake(): Promise<void> {
    const [fromS, toS] = this.#course.stands ?? [0, 0];
    const now = this.#nowMs();
    if (now >= fromS * 1_000 && now < toS * 1_000) await rest(toS * 1_000 - now);
  }
  async #work(): Promise<void> {
    this.#runs = true;
    for (let owedMs = 0; this.#line.length > 0;) {
      await this.awake();
      const one = this.#line.shift()!;
      if (!one.isTask && this.#nowMs() - one.atMs > 10_000) { this.counts.dropped += 1; continue; }
      // The stand-in's clock has no less than a millisecond.
      owedMs += 1_000 / this.#course.turns;
      if (owedMs >= 1) { const ms = Math.floor(owedMs); owedMs -= ms; await rest(ms); }
      this.done += 1;
      const by = one.isTask ? this.tasks : this.questions;
      by[kindOf(one.of)] = (by[kindOf(one.of)] ?? 0) + 1;
      if (one.isLeft) this.counts.forNobody += 1;
      one.go();
    }
    this.#runs = false;
  }
}

const given = new AsyncLocalStorage<{ readonly untilMs?: number; readonly left?: AbortSignal }>();
const connection = {
  withDeadline: async (until: number, call: () => Promise<unknown>) => await given.run({ ...given.getStore(), untilMs: until }, call),
  withAbortSignal: async (left: AbortSignal, call: () => Promise<unknown>) => await given.run({ ...given.getStore(), left }, call),
};

/** Each Activity waits for a place of its queue's Worker. */
function inPlaces(activities: Readonly<Record<string, Handler>>, queues: Readonly<Record<string, number>>): Readonly<Record<string, Handler>> {
  const free = new Map(Object.entries(queues));
  const lines = new Map<string, (() => void)[]>(Object.keys(queues).map((queue) => [queue, []]));
  return Object.fromEntries(Object.entries(activities).map(([name, work]) => [name, async (...args: unknown[]) => {
    const queue = Context.current().info.taskQueue;
    const line = lines.get(queue);
    assert.ok(line !== undefined, `no Worker serves ${queue}`);
    if (free.get(queue)! > 0) free.set(queue, free.get(queue)! - 1); else await new Promise<void>((begin) => { line.push(begin); });
    try { return await work(...args); } finally { const next = line.shift(); if (next === undefined) free.set(queue, free.get(queue)! + 1); else next(); }
  }]));
}

async function course(context: TestContext, name: string, its: Course) {
  const { leaves, candidates, perSecond, sendS, endS, silent = 0 } = its;
  const names = Array.from({ length: its.names ?? 20 }, (_, at) => `Payment ${String(at)}`);
  context.mock.method(console, "log", () => undefined);
  let temporal: TemporalStandIn;
  const nowMs = (): number => temporal.now - beganMs;
  const own = new OneWorker(its, nowMs);
  /** Since when Temporal shows a Workflow Task that nobody did. */
  const owed = new Map<string, number>();
  const taken = new Map<string, number>();
  let rooms = 0;
  const workflow = overQueryService({ getHandle: (id: string) => ({
    signal: async (...args: unknown[]) => { await own.awake(); await (temporal.client().workflow.getHandle(id).signal as Handler)(...args); },
    describe: async () => {
      await own.awake();
      const at = owed.get(id);
      return { status: { code: 1 }, raw: { pendingWorkflowTask: at === undefined ? null : { attempt: isSilent(id) && nowMs() - at >= 30_000 ? 2 : 1, scheduledTime: { seconds: Math.floor((beganMs + at) / 1_000), nanos: (beganMs + at) % 1_000 * 1e6 } } } };
    },
  }) }, async ({ workflowId, name: query, args }) => {
    await own.awake();
    const { untilMs = Infinity, left } = given.getStore() ?? {};
    const gone = new AbortController();
    try {
      const won = await Promise.race([isSilent(workflowId) ? new Promise<void>(() => undefined) : own.turn(workflowId, false, gone.signal), rest(Math.max(0, untilMs - Date.now())).then(() => "deadline"),
        new Promise<string>((resolve) => { left?.addEventListener("abort", () => { resolve("left"); }); })]);
      if (typeof won === "string") { await own.awake(); throw Object.assign(new Error(won), { code: 4 }); }
      return { answered: temporal.peek(workflowId, query, ...args) };
    } finally { gone.abort(); }
  });
  Object.assign((workflow as unknown as { readonly connection: object }).connection, connection);
  const intake = await load("intake-activities", `?${name}`) as typeof import("../../src/intake-activities.ts");
  const ours = intake.createIntakeActivities({ workflow, options: { namespace: "default" } } as never, true, undefined, (async (_: unknown, id: string) => isSilent(id) ? "silent" : "waits") as never) as unknown as Readonly<Record<string, Handler>>;
  const base = intake.createIntakeActivities(undefined, true) as unknown as Readonly<Record<string, Handler>>;
  const awake = (work: Handler): Handler => async (...args) => { await own.awake(); return await work(...args); };
  const endedMs = new Map<string, number>();

  /** An instance with one wait: it stores its entry, takes the Message that is meant for it, has the entry removed and ends. */
  const runInstance = async ({ of, mark, key, accepts }: { readonly of: string; readonly mark: number; readonly key: string | null; readonly accepts: boolean }): Promise<void> => {
    const { workflowId } = workflowInfo();
    const entry = { instance: workflowId, life: 1, revision: 1, wait: "W 1 ", name: of, key, vars: key === null ? [["orderId", mark]] : null } as unknown as HeldEntry;
    const part = partId(name, of);
    let [isStored, isTaken] = [false, false];
    const standing = () => ({ kind: "waits", life: 1, revision: 1, waits: [["W 1 ", 1]], accepts: accepts ? [["W 1 ", { processInstanceId: workflowId, elementId: "W", activation: 1 }, { name: of }]] : [] });
    setHandler(defineQuery("intakeAskTogether") as never, ((asks: readonly unknown[]) => asks.map(() => isStored ? standing() : { kind: "again" })) as never);
    setHandler(defineSignal("intakeStored") as never, (() => { isStored = true; }) as never);
    setHandler(defineSignal<[WordMessage]>("intakeWord") as never, (async ({ from, id, take }: WordMessage) => {
      let answer: unknown = standing();
      if (take !== undefined && Date.now() > take.untilMs) answer = { kind: "late" };
      else if (take !== undefined && accepts && !isTaken) { taken.set(workflowId, (taken.get(workflowId) ?? 0) + 1); answer = { kind: "taken", answer: { kind: "committed" } }; }
      await getExternalWorkflowHandle(from).signal(defineSignal("intakeWordAnswer") as never, id, answer).catch(() => undefined);
      if ((answer as { readonly kind: string }).kind === "taken") isTaken = true;
    }) as never);
    setHandler(defineSignal<[DeliverMessage]>("intakeDeliver") as never, (async ({ command }: DeliverMessage) => {
      const isMine = accepts && !isTaken;
      if (isMine) taken.set(workflowId, (taken.get(workflowId) ?? 0) + 1);
      await getExternalWorkflowHandle(command).signal(defineSignal("intakeAnswer") as never, { kind: isMine ? "committed" : "skipped" }).catch(() => undefined);
      if (isMine) isTaken = true;
    }) as never);
    setHandler(defineSignal<[string]>("intakeSummon") as never, (async (room: string) => { await getExternalWorkflowHandle(room).signal(defineSignal("intakeCanAnswer") as never).catch(() => undefined); }) as never);
    const say = async (message: EntriesMessage): Promise<void> => { await getExternalWorkflowHandle(part).signal(defineSignal("intakeEntries") as never, message); };
    await say({ from: workflowId, puts: [{ id: 1, entry }], removals: [] });
    await condition(() => isTaken);
    const { vars: _, ...removed } = entry;
    await say({ from: workflowId, puts: [], removals: [{ ...removed, revision: 2 }] });
  };
  temporal = new TemporalStandIn({ now: beganMs - aheadS * 1_000, scheduler: inOrder,
    turnOf: async (id) => { const at = nowMs(); owed.set(id, at); if (id.startsWith("intake-room:")) rooms += 1; if (isSilent(id) && at > -1_000) await new Promise(() => undefined); await own.turn(id, true); owed.delete(id); },
    workflows: { ...Object.fromEntries(Object.entries(workflows).filter(([type]) => type.startsWith("runIntake"))), runInstance,
      runIntakeCommand: async (args: CommandArgs) => { const outcome = await workflows.runIntakeCommand(args); endedMs.set(workflowInfo().workflowId, Date.now() - beganMs); return outcome; } } as never,
    activities: inPlaces({ ...Object.fromEntries(Object.entries({ ...intake.createIntakeLocalActivities(), ...intake.createRoomLocalActivities(), ...ours, enterRoom: base["enterRoom"]! }).map(([id, work]) => [id, awake(work as Handler)])) },
      { q: 100, s: intakePlaces.searches, [roomQueue("q")]: intakePlaces.rooms }) as never });
  const until = async (ms: number): Promise<void> => {
    if (ms <= nowMs()) return;
    void temporal.as("a clock", () => rest(ms - nowMs()));
    await temporal.settle(() => nowMs() >= ms, { patient: true, limit: 9_000_000 });
  };
  const nameOf = (at: number): string => names[at % names.length]!;
  const start = (type: string, workflowId: string, args: unknown): void => { void temporal.as("a client", async () => { await temporal.client().workflow.start(type, { workflowId, taskQueue: "q", args: [args] as never }); }); };
  for (const part of new Set(names.map((of) => partId(name, of)))) start("runIntakePart", part, { limits: { most: 700, rest: 500, perSecond: 100_000, runEvents: 2_000, carries: true }, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 });
  const told: { readonly id: string; readonly isSilent: boolean; readonly fromMs: number; outcome: CommandOutcome | null }[] = [];
  const begins = (at: number, kind: string): void => {
    for (let one = 0; one < (kind === "silent" ? 1 : candidates); one += 1) {
      start("runInstance", `${kind}-${String(at)}#${String(one)}`, { of: nameOf(at), mark: kind === "silent" ? 1_000_000 + at : at, key: candidates > 1 && (kind !== "silent" || its.byKey === true) ? `key ${kind} ${String(at)}` : null, accepts: one === 0 });
    }
  };
  const send = (at: number, kind: string): void => {
    const id = `intake-command:${kind}-${String(at)}`;
    const mine = { id, isSilent: kind === "silent", fromMs: nowMs(), outcome: null as CommandOutcome | null };
    told.push(mine);
    const isKeyed = candidates > 1 && (kind !== "silent" || its.byKey === true);
    const args: CommandArgs = { population: name, command: populationPort.decodeCommand("publish", isKeyed ? keyedPublicationOf(id, nameOf(at), `key ${kind} ${String(at)}`) : publicationOf(id, nameOf(at), String(at))).command,
      look: { name: nameOf(at), ...isKeyed ? { key: `key ${kind} ${String(at)}` } : {}, vars: isKeyed ? [] : [["orderId", kind === "silent" ? 1_000_000 + at : at]] }, turn: null, search: "s", ...its.places === true ? {} : { asks: "word", leavesLooks: leaves } };
    void temporal.as("a client", async () => {
      const { workflow: client } = temporal.client();
      await client.start("runIntakeCommand", { workflowId: id, taskQueue: "q", args: [args] as never });
      mine.outcome = await client.getHandle(id).result() as CommandOutcome;
    });
  };
  const open: Record<string, number> = {};
  let [oldAt170, usedFrom, used] = [-1, 0, 0];
  const marks = [0, 29, 50, 110, 170, 230, 290, 350, 410].filter((s) => s <= endS);
  const mark = async (toS: number): Promise<void> => {
    while (marks[0] !== undefined && marks[0] <= toS) {
      const s = marks.shift()!;
      await until(s * 1_000);
      if (s === 0) usedFrom = own.done;
      if (s === 29) used = (own.done - usedFrom) / 29;
      open[s] = told.filter((one) => one.outcome === null && !one.isSilent).length;
      if (s === 170) oldAt170 = told.filter((one) => one.outcome === null && !one.isSilent && one.fromMs < 50_000).length;
    }
  };
  if (silent > 0) { await until(-aheadS * 1_000 + 500); for (let at = 0; at < silent; at += 1) { await until(-aheadS * 1_000 + 500 + at * 50); begins(at, "silent"); } }
  for (let at = -aheadS * 10; at < Math.max(sendS * 10, silent); at += 1) {
    await mark(at / 10 - 0.001);
    await until(at * 100);
    const isOne = at % (10 / perSecond) === 0;
    // Waits begin for as long as Messages are sent, also those whose Message would come later.
    if (isOne && at < sendS * 10) begins(at + aheadS * 10, "instance");
    if (isOne && at >= 0 && at < sendS * 10) send(at, "instance");
    if (at >= 0 && at < silent) send(at, "silent");
  }
  await mark(endS);
  context.mock.restoreAll();
  const healthy = told.filter((one) => !one.isSilent).map(({ id, fromMs }) => endedMs.has(id) ? endedMs.get(id)! - fromMs : Infinity).sort((left, right) => left - right);
  const share = (of: number): number | null => healthy[Math.max(0, Math.ceil(of * healthy.length) - 1)] ?? null;
  const kinds: Record<string, number> = {};
  for (const { outcome, isSilent: hangs } of told) { const kind = `${hangs ? "silent " : ""}${outcome === null ? "open" : outcome.code ?? outcome.kind}`; kinds[kind] = (kinds[kind] ?? 0) + 1; }
  const result = { leaves, kinds, open, oldAt170, medianMs: share(0.5), p95Ms: share(0.95), maxMs: share(1), usedASecond: used, turns: own.done, tasks: own.tasks, questions: own.questions, ...own.counts, rooms, sent: told.length, taken: taken.size, twice: [...taken.values()].filter((count) => count > 1).length };
  context.diagnostic(`RESULT ${name} ${JSON.stringify(result)}`);
  assert.equal(result.twice, 0);
  return result;
}

/** What a second of ten Messages needs, as read from the first two courses; the Worker of each use follows from it. */
const need = { 1: Number(process.env["NEED_1"] ?? 0), 3: Number(process.env["NEED_3"] ?? 0) } as const;
for (const candidates of [1, 3] as const) {
  test(`the need with ${String(candidates)}`, async (context) => { await course(context, `need-${String(candidates)}`, { turns: 1_000, leaves: false, candidates, perSecond: 10, sendS: 40, endS: 50 }); });
  test(`places, ${String(candidates)} that may match, a stop of 20 s at 75 %`, async (context) => {
    await course(context, `places-${String(candidates)}-75`, { turns: need[candidates] / 0.75, leaves: false, places: true, candidates, stands: [30, 50], perSecond: 10, sendS: 240, endS: 240 });
  });
  for (const silent of [0, 1_000]) test(`places, ${String(candidates)} that may match, beside ${String(silent)} silent instances`, async (context) => {
    await course(context, `places-beside-${String(candidates)}-${String(silent)}`, { turns: need[candidates] / 0.75, leaves: false, places: true, candidates, perSecond: 5, sendS: 110, silent, endS: 170 });
  });
  if (candidates === 3) for (const way of ["places", "left"] as const) for (const silent of [0, 1_000]) test(`${way}, 3 that may match, beside ${String(silent)} silent instances, all by key`, async (context) => {
    await course(context, `keyed-${way}-${String(silent)}`, { turns: need[3] / 0.75, leaves: way === "left", ...way === "places" ? { places: true } : {}, candidates, byKey: true, perSecond: 5, sendS: 110, silent, endS: 170 });
  });
  for (const leaves of [false, true]) {
    for (const use of [50, 75, 90] as const) test(`${leaves ? "left" : "gives way"}, ${String(candidates)} that may match, a stop of 20 s at ${String(use)} %`, async (context) => {
      await course(context, `shared-${leaves ? "left" : "way"}-${String(candidates)}-${String(use)}`, { turns: need[candidates] / (use / 100), leaves, candidates, stands: [30, 50], perSecond: 10, sendS: 240, endS: 410 });
    });
    for (const use of [50, 75, 90] as const) test(`${leaves ? "left" : "gives way"}, ${String(candidates)} that may match, 200 names, a stop of 20 s at ${String(use)} %`, async (context) => {
      await course(context, `names-${leaves ? "left" : "way"}-${String(candidates)}-${String(use)}`, { turns: need[candidates] / (use / 100), leaves, candidates, names: 200, stands: [30, 50], perSecond: 10, sendS: 240, endS: 410 });
    });
    for (const silent of [0, 1_000]) test(`${leaves ? "left" : "gives way"}, ${String(candidates)} that may match, beside ${String(silent)} silent instances`, async (context) => {
      await course(context, `shared-beside-${leaves ? "left" : "way"}-${String(candidates)}-${String(silent)}`, { turns: need[candidates] / 0.75, leaves, candidates, perSecond: 5, sendS: 110, silent, endS: 170 });
    });
  }
}
