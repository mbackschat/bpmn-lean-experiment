/** PROBE, never merged: the ways in which a command learns what an instance says (`AsksBy`), each in the same courses; limits in INTAKE-9-ASKING.md. */
import assert from "node:assert/strict";
import { AsyncLocalStorage } from "node:async_hooks";
import { test, type TestContext } from "node:test";

import { Context } from "@temporalio/activity";
import { defaultPayloadConverter } from "@temporalio/client";

import type { AsksBy, CommandArgs, CommandOutcome, Look, WordMessage } from "../../src/intake.ts";
import { overQueryService } from "../fixtures/query-service.ts";
import { TemporalStandIn, condition, defineSignal, getExternalWorkflowHandle, inOrder, proxyActivities, setHandler, workflowInfo } from "../temporal-stand-in.ts";
import { publicationOf } from "./throughput-model.ts";

Object.assign(process.env, { INTAKE_PER_SECOND: "100000" });
const load = (module: string, copy = ""): Promise<unknown> => import(new URL(`../../dist/${module}.js${copy}`, import.meta.url).href);
/** As a Worker process that has just begun. */
const newProcess = async (name: string): Promise<typeof import("../../src/intake-activities.ts")> => await load("intake-activities", `?${name}`) as typeof import("../../src/intake-activities.ts");
const workflows = await load("intake-workflows") as typeof import("../../src/intake-workflows.ts");
const { populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const { roomQueue } = await load("handler-queue") as typeof import("../../src/handler-queue.ts");
const { intakePlaces } = await load("worker") as typeof import("../../src/worker.ts");

const beganMs = 1_800_000_000_000;
const rest = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });
const intakes = Object.fromEntries(Object.entries(workflows).filter(([name]) => name.startsWith("runIntake")));
type Handler = (...args: unknown[]) => Promise<unknown>;

/** Each Activity waits for a place of its queue's Worker, as on a real one. */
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

const given = new AsyncLocalStorage<{ readonly untilMs?: number; readonly left?: AbortSignal }>();
const connection = {
  withDeadline: async (until: number, call: () => Promise<unknown>) => await given.run({ ...given.getStore(), untilMs: until }, call),
  withAbortSignal: async (left: AbortSignal, call: () => Promise<unknown>) => await given.run({ ...given.getStore(), left }, call),
};

/** The instances' one Worker: one turn after the other. A question older than ten seconds the server has dropped; a stored word stays. A cold instance costs `cold` turns more, once. */
class OneWorker {
  readonly counts = { questions: 0, forNobody: 0, dropped: 0, words: 0 };
  readonly #line: { readonly to: string; readonly atMs: number; readonly isStored: boolean; isLeft: boolean; readonly done: () => void }[] = [];
  readonly #warm = new Set<string>();
  #runs = false;
  readonly #course: Pick<Course, "turns" | "stands" | "cold">;
  readonly #nowMs: () => number;
  constructor(course: Pick<Course, "turns" | "stands" | "cold">, nowMs: () => number) { [this.#course, this.#nowMs] = [course, nowMs]; }
  turn(to: string, isStored: boolean, left?: AbortSignal): Promise<void> {
    return new Promise((done) => {
      const one = { to, atMs: this.#nowMs(), isStored, isLeft: false, done };
      left?.addEventListener("abort", () => { one.isLeft = true; });
      this.#line.push(one);
      if (!this.#runs) void this.#work();
    });
  }
  async #work(): Promise<void> {
    this.#runs = true;
    const { turns, stands = [0, 0], cold = 0 } = this.#course;
    while (this.#line.length > 0) {
      const now = this.#nowMs();
      if (now >= stands[0] * 1_000 && now < stands[1] * 1_000) { await rest(stands[1] * 1_000 - now); continue; }
      const one = this.#line.shift()!;
      if (!one.isStored && now - one.atMs > 10_000) { this.counts.dropped += 1; continue; }
      const units = this.#warm.has(one.to) ? 1 : 1 + cold;
      this.#warm.add(one.to);
      await rest(units * 1_000 / turns);
      this.counts[one.isStored ? "words" : "questions"] += 1;
      if (one.isLeft) this.counts.forNobody += 1;
      one.done();
    }
    this.#runs = false;
  }
}

interface Course {
  readonly asks: AsksBy;
  /** Turns a second that the instances' Worker does. */
  readonly turns: number;
  readonly stands?: readonly [fromS: number, toS: number];
  readonly cold?: number;
  readonly perSecond: number; readonly sendS: number; readonly endS: number;
  /** So many instances may match each Message, and only asking tells which. */
  readonly candidates?: number;
  /** So many instances that never answer, each met by one Message of its own, ten a second from the beginning. */
  readonly silent?: number;
  readonly processes?: number;
  /** All Messages go to so many instances in turn, instead of each to one of its own. */
  readonly shared?: number;
  /** Each instance takes a Message that it is handed in time. */
  readonly takes?: boolean;
  /** What Temporal shows of the silent ones, and when they answer again after all. */
  readonly why?: "silent" | "waits" | "away"; readonly backS?: number;
  /** The healthy Messages come by chance at the same mean rate instead of evenly. */
  readonly seed?: number;
}
const isSilent = (id: string): boolean => id.startsWith("silent");

async function course(context: TestContext, name: string, { asks, perSecond, sendS, endS, candidates = 1, silent = 0, processes = 1, shared, takes = false, why = "silent", backS, seed, ...worker }: Course) {
  context.mock.method(console, "log", () => undefined);
  let temporal: TemporalStandIn;
  const nowMs = (): number => temporal.now - beganMs;
  const own = new OneWorker(worker, nowMs);
  const seen = { looks: 0, silentQuestions: 0, silentWords: 0, most: 0, described: 0 };
  let under = 0;
  /** Since when Temporal would show a Workflow Task of the instance that nobody did. */
  const owed = new Map<string, number>();
  /** The last word that came to an instance and that nobody has read. */
  const unread = new Map<string, string>();
  /** How often an instance took a Message that it was handed. */
  const taken = new Map<string, number>();
  const workflow = overQueryService({ getHandle: (id: string) => ({ signal: async () => undefined, describe: async () => {
    seen.described += 1;
    const at = owed.get(id);
    return { raw: { pendingWorkflowTask: at === undefined ? null : { attempt: isSilent(id) && Date.now() - at >= 30_000 ? 2 : 1, scheduledTime: { seconds: Math.floor(at / 1_000), nanos: at % 1_000 * 1e6 } } } };
  } }) }, async ({ workflowId, args }) => {
    under += 1;
    seen.most = Math.max(seen.most, under);
    const { untilMs = Infinity, left } = given.getStore() ?? {};
    const gone = new AbortController();
    try {
      if (workflowId.startsWith("intake-part:")) {
        seen.looks += 1;
        await rest(30);
        return { answered: { puts: 1, entries: (args[0] as readonly Look[]).map(({ name: of }) => Array.from({ length: isSilent(of) ? 1 : candidates }, (_, at) => ({ instance: `${of}#${String(at)}`, life: 1, revision: 1, wait: "W 1 ", name: of, key: null, vars: candidates > 1 ? null : [["orderId", 0]] }))) } };
      }
      if (isSilent(workflowId)) seen.silentQuestions += 1;
      const won = await Promise.race([isSilent(workflowId) ? new Promise<void>(() => undefined) : own.turn(workflowId, false, gone.signal), rest(Math.max(0, untilMs - Date.now())).then(() => "deadline"),
        new Promise<string>((resolve) => { left?.addEventListener("abort", () => { resolve("left"); }); })]);
      if (typeof won === "string") throw Object.assign(new Error(won), { code: 4 });
      return { answered: (args[0] as readonly unknown[]).map(() => answerNow) };
    } finally { under -= 1; gone.abort(); }
  });
  Object.assign((workflow as unknown as { readonly connection: object }).connection, connection);
  const workflowService = { getWorkflowExecutionHistoryReverse: async ({ execution: { workflowId } }: { readonly execution: { readonly workflowId: string } }) => ({ nextPageToken: null, history: { events:
    unread.has(workflowId) ? [{ workflowExecutionSignaledEventAttributes: { input: { payloads: [defaultPayloadConverter.toPayload({ id: unread.get(workflowId) })] } } }] : [{ workflowTaskCompletedEventAttributes: {} }] } }) };
  const answerNow = { kind: "waits", life: 1, revision: 1, waits: [["W 1 ", 1]], accepts: [] };
  const base = await newProcess(name);
  const all = await Promise.all(Array.from({ length: processes }, async (_, at) => (await newProcess(`${name}-${String(at)}`)).createIntakeActivities({ workflow, workflowService, options: { namespace: "default" } } as never, true, undefined, (async () => why) as never)));
  /** When each command's Workflow ended: its client hears it only at whole seconds. */
  const endedMs = new Map<string, number>();
  let turn = 0;
  const next = () => all[turn++ % processes]!;
  const by = (activity: "findReceivers" | "askSilent" | "seeSilent" | "hasRead"): Handler => async (...args) => await (next()[activity] as unknown as Handler)(...args);
  const { doTurn } = proxyActivities({ startToCloseTimeout: "600m", taskQueue: "line" } as never) as { readonly doTurn: (id: string) => Promise<void> };
  /** An instance: it does in one turn of its Worker whatever is stored by then, and answers each word once. */
  const runInstance = async (): Promise<void> => {
    const { workflowId } = workflowInfo();
    const came: (() => Promise<void>)[] = [];
    setHandler(defineSignal<[WordMessage]>("intakeWord") as never, ((({ from, id, take }: WordMessage) => { unread.set(workflowId, id); came.push(async () => {
      const isLate = take !== undefined && Date.now() > take.untilMs;
      if (takes && take !== undefined && !isLate) taken.set(workflowId, (taken.get(workflowId) ?? 0) + 1);
      await getExternalWorkflowHandle(from).signal(defineSignal("intakeWordAnswer") as never, id, isLate ? { kind: "late" } : takes && take !== undefined ? { kind: "taken", answer: { kind: "committed" } } : answerNow);
    }); }) as never));
    setHandler(defineSignal<[string]>("intakeSummon") as never, ((room: string) => { came.push(async () => { await getExternalWorkflowHandle(room).signal(defineSignal("intakeCanAnswer") as never); }); }) as never);
    for (;;) {
      await condition(() => came.length > 0);
      await doTurn(workflowId);
      await Promise.all(came.splice(0).map(async (tell) => { await tell().catch(() => undefined); }));
    }
  };
  temporal = new TemporalStandIn({ now: beganMs, scheduler: inOrder, workflows: { ...intakes, runInstance, runIntakeCommand: async (args: CommandArgs) => { const outcome = await workflows.runIntakeCommand(args); endedMs.set(workflowInfo().workflowId, Date.now() - beganMs); return outcome; } } as never, activities: inPlaces({ ...base.createIntakeActivities(undefined, true), ...base.createIntakeLocalActivities(), ...base.createRoomLocalActivities(),
    findReceivers: by("findReceivers"), askSilent: by("askSilent"), seeSilent: by("seeSilent"), hasRead: by("hasRead"),
    doTurn: (async (id: string) => { owed.set(id, Date.now()); if (isSilent(id)) { seen.silentWords += 1; await (backS === undefined ? new Promise(() => undefined) : rest(Math.max(0, backS * 1_000 - nowMs()))); } await own.turn(id, true); owed.delete(id); unread.delete(id); }) as unknown as Handler } as never,
  { q: 100, line: Infinity, s: processes * intakePlaces.searches, [roomQueue("q")]: processes * intakePlaces.rooms }) as never });
  const until = async (ms: number): Promise<void> => {
    if (ms <= nowMs()) return;
    void temporal.as("a clock", () => rest(ms - nowMs()));
    await temporal.settle(() => nowMs() >= ms, { patient: true, limit: 6_000_000 });
  };
  const begun = new Set<string>();
  const told: { readonly name: string; readonly fromMs: number; toMs: number | null; outcome: CommandOutcome | null }[] = [];
  const send = (of: string, at = 0): void => {
    const id = `m-${of}-${String(at)}`;
    const mine = { name: of, fromMs: nowMs(), toMs: null as number | null, outcome: null as CommandOutcome | null };
    told.push(mine);
    const args: CommandArgs = { population: name, command: populationPort.decodeCommand("publish", publicationOf(id, of, "nobody")).command, look: { name: of, vars: [] }, turn: null, search: "s", asks };
    void temporal.as("a client", async () => {
      const { workflow: client } = temporal.client();
      if (!begun.has(of)) { begun.add(of); for (let one = 0; one < (isSilent(of) ? 1 : candidates); one += 1) await client.start("runInstance", { workflowId: `${of}#${String(one)}`, taskQueue: "q", args: [] as never }); }
      await client.start("runIntakeCommand", { workflowId: id, taskQueue: "q", args: [args] as never });
      mine.outcome = await client.getHandle(id).result() as CommandOutcome;
      mine.toMs = endedMs.get(id) ?? Date.now() - beganMs;
    });
  };
  const open: Record<string, number> = {};
  const marks = [29, 50, 110, 170, 230, 290, 350, 410];
  let oldAt170 = -1;
  const mark = async (toS: number): Promise<void> => {
    for (const s of marks.splice(0, marks.findIndex((each) => each > toS) < 0 ? marks.length : marks.findIndex((each) => each > toS))) {
      await until(s * 1_000);
      open[s] = told.filter(({ name: of, outcome }) => outcome === null && !isSilent(of)).length;
      if (s === 170) oldAt170 = told.filter(({ name: of, outcome, fromMs }) => outcome === null && !isSilent(of) && fromMs < 50_000).length;
    }
  };
  let state = seed ?? 0;
  const chance = (): number => { state = Math.imul(state ^ (state >>> 15), 0x2c1b3c6d) + 0x6d2b79f5 | 0; return ((state ^ (state >>> 13)) >>> 0) / 2 ** 32; };
  /** How many come in this tenth of a second (Poisson). */
  const byChance = (): number => { if (seed === undefined) return 0; let count = 0; for (let left = chance(), least = Math.exp(-perSecond / 10); left > least; left *= chance()) count += 1; return count; };
  for (let at = 0; at < 10 * Math.max(sendS, silent / 10); at += 1) {
    await mark(at / 10 - 0.001);
    await until(at * 100);
    if (at < silent) send(`silent-${String(at)}`);
    for (let more = at < sendS * 10 ? byChance() : 0; more > 0; more -= 1) send(`r-${String(at)}-${String(more)}`);
    if (seed === undefined && at < sendS * 10 && at % (10 / perSecond) === 0) send(`i-${String(shared === undefined ? at : at % shared)}`, at);
  }
  await mark(endS);
  const isOpen = (): number => told.filter(({ outcome }) => outcome === null).length;
  for (let s = Math.max(sendS, silent / 10) + 30; s <= endS && (isOpen() > 0 || s <= (backS ?? 0) + 60); s += 30) await until(s * 1_000);
  context.mock.restoreAll();
  const times = (those: (of: string) => boolean): readonly number[] => told.filter(({ name: of }) => those(of)).map(({ fromMs, toMs }) => toMs === null ? Infinity : toMs - fromMs).sort((left, right) => left - right);
  const share = (its: readonly number[], of: number): number | null => its[Math.max(0, Math.ceil(of * its.length) - 1)] ?? null;
  const kinds: Record<string, number> = {};
  for (const { name: of, outcome } of told) { const kind = `${isSilent(of) ? "silent " : ""}${outcome === null ? "open" : outcome.code ?? outcome.kind}`; kinds[kind] = (kinds[kind] ?? 0) + 1; }
  const [healthy, silents] = [times((of) => !isSilent(of)), times(isSilent)];
  const result = { asks, kinds, open, oldAt170, medianMs: share(healthy, 0.5), p95Ms: share(healthy, 0.95), maxMs: share(healthy, 1), silentFirstMin: (silents[0] ?? 0) / 60_000, silentLastMin: (silents.at(-1) ?? 0) / 60_000, turns: own.counts, seen, taken: taken.size, twice: [...taken.values()].filter((count) => count > 1).length, sent: told.length, endedS: nowMs() / 1_000 };
  context.diagnostic(`RESULT ${name} ${JSON.stringify(result)}`);
  return result;
}

const ways: readonly AsksBy[] = ["places", "summons", "question", "listen", "listenFree", "word"];
for (const asks of ways) {
  for (const [use, turns] of [[50, 20], [75, 14], [90, 11]] as const) test(`${asks}, a stop of 20 s at ${String(use)} %`, async (context) => {
    await course(context, `stop-${asks}-${String(use)}`, { asks, turns, stands: [30, 50], perSecond: 10, sendS: 240, endS: 600 });
  });
  // The summons needs more than the two minutes of processor time that one course may take here, so it is also read up to the two minutes behind the return alone.
  for (const [use, turns] of [[50, 20], [75, 14]] as const) test(`${asks}, only up to second 171, a stop of 20 s at ${String(use)} %`, async (context) => {
    await course(context, `short-${asks}-${String(use)}`, { asks, turns, stands: [30, 50], perSecond: 10, sendS: 171, endS: 171 });
  });
  for (const silent of [0, 1_000]) test(`${asks}, beside ${String(silent)} silent instances`, async (context) => {
    await course(context, `silent-${asks}-${String(silent)}`, { asks, turns: 10, perSecond: 5, sendS: 180, silent, endS: silent === 0 ? 300 : 3_000 });
  });
  for (const candidates of [3, 30]) test(`${asks}, a stop of 20 s at 75 % with ${String(candidates)} instances that may match each Message`, async (context) => {
    await course(context, `several-${asks}-${String(candidates)}`, { asks, turns: 14 * candidates / (candidates > 3 ? 10 : 1), stands: [30, 50], perSecond: candidates > 3 ? 1 : 10, sendS: 240, candidates, endS: 600 });
  });
  for (const silent of [1_000]) test(`${asks}, healthy ones alone beside ${String(silent)} silent instances`, async (context) => {
    await course(context, `beside-${asks}`, { asks, turns: 10, perSecond: 5, sendS: 180, silent, endS: 240 });
  });
  test(`${asks}, healthy ones with 3 instances that may match each, beside 1000 silent instances`, async (context) => {
    await course(context, `beside-several-${asks}`, { asks, turns: 30, candidates: 3, perSecond: 5, sendS: 180, silent: 1_000, endS: 240 });
  });
  test(`${asks}, 40 Messages a second in four processes, a stop of 20 s at 75 %`, async (context) => {
    await course(context, `four-${asks}`, { asks, turns: 56, seed: 20_270_102, stands: [30, 50], perSecond: 40, sendS: 171, processes: 4, endS: 300 });
  });
  for (const candidates of [1, 3]) test(`${asks}, the commands in eight processes, ${String(candidates)} that may match each, a stop of 20 s at 75 %`, async (context) => {
    await course(context, `eight-${asks}-${String(candidates)}`, { asks, turns: 14 * candidates, candidates, stands: [30, 50], perSecond: 10, sendS: 240, processes: 8, endS: 600 });
  });
  for (const use of [75, 90] as const) test(`${asks}, Messages by chance, a stop of 20 s at ${String(use)} %`, async (context) => {
    await course(context, `chance-${asks}-${String(use)}`, { asks, turns: use === 75 ? 14 : 11, seed: 20_270_102, stands: [30, 50], perSecond: 10, sendS: 240, endS: 600 });
  });
  test(`${asks}, all Messages to 20 instances, a stop of 20 s at 75 %`, async (context) => {
    await course(context, `shared-${asks}`, { asks, turns: 14, shared: 20, stands: [30, 50], perSecond: 10, sendS: 240, endS: 600 });
  });
  test(`${asks}, cold instances that take eight turns to be rebuilt, a stop of 20 s at 75 %`, async (context) => {
    await course(context, `cold-${asks}`, { asks, turns: 126, cold: 8, stands: [30, 50], perSecond: 10, sendS: 240, endS: 600 });
  });
}

test("a Message as a stored word is taken once or refused without effect, also by an instance that comes back late", async (context) => {
  const common = { asks: "word", turns: 20, perSecond: 1, sendS: 10, silent: 50, takes: true } as const;
  // Silent for 15 minutes: refused, and the word that still lies there changes nothing when it is read.
  const silent = await course(context, "back-silent", { ...common, backS: 900, endS: 1_200 });
  assert.deepEqual([silent.kinds, silent.taken, silent.twice], [{ committed: 10, "silent no-answer": 50 }, 10, 0]);
  assert.equal(silent.turns.words, 60, "each silent instance read after all what was stored for it, in one turn");
  // Back after three minutes.
  const soon = await course(context, "back-soon", { ...common, backS: 180, endS: 1_200 });
  assert.deepEqual([soon.kinds, soon.taken, soon.twice], [{ committed: 10, "silent committed": 50 }, 60, 0]);
  // In the line of the rebuilds for 20 minutes, and nobody served it for an hour: no time of a silence, so nobody is refused.
  for (const [why, backS] of [["waits", 1_200], ["away", 3_600]] as const) {
    const late = await course(context, `back-${why}`, { ...common, why, backS, endS: 4_000 });
    assert.deepEqual([late.kinds, late.taken, late.twice], [{ committed: 10, "silent committed": 50 }, 60, 0]);
  }
});
