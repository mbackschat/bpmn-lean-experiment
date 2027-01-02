/**
 * PROBE, never merged: whoever is slow and healthy is heard at some time (rules 7 and 32), also where many are asked at once, and nobody waits without end or
 * without being told. The first two courses are those of the cold reading of 2 January 2027 (`review-intake-cures.md`), in which 900 of 900 Messages stayed open.
 */
import assert from "node:assert/strict";
import { AsyncLocalStorage } from "node:async_hooks";
import { test, type TestContext } from "node:test";

import { Context } from "@temporalio/activity";

import type { CommandArgs, CommandOutcome, Look } from "../../src/intake.ts";
import { overQueryService } from "../fixtures/query-service.ts";
import { TemporalStandIn, condition, defineSignal, inOrder, setHandler, workflowInfo } from "../temporal-stand-in.ts";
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

/** How long the question under way may take, as the service hears it. */
const given = new AsyncLocalStorage<{ readonly untilMs?: number; readonly left?: AbortSignal }>();
const connection = {
  withDeadline: async (until: number, call: () => Promise<unknown>) => await given.run({ ...given.getStore(), untilMs: until }, call),
  withAbortSignal: async (left: AbortSignal, call: () => Promise<unknown>) => await given.run({ ...given.getStore(), left }, call),
};
const asksFor = (): number => Math.max(0, (given.getStore()?.untilMs ?? Infinity) - Date.now());

type Serves = (to: string, nowMs: () => number) => Promise<void>;
/** One Worker that answers one question after the other, `perSecond` of them, and stands still meanwhile; it answers also those whose caller has gone, but none that is older than ten seconds (the server's time-out on a Worker's own queue). */
function oneByOne(perSecond: number, standsFromS: number, standsToS: number): Serves {
  const line: { readonly atMs: number; readonly done: () => void }[] = [];
  let runs = false;
  const work = async (nowMs: () => number): Promise<void> => {
    runs = true;
    while (line.length > 0) {
      if (nowMs() >= standsFromS * 1_000 && nowMs() < standsToS * 1_000) { await rest(standsToS * 1_000 - nowMs()); continue; }
      const one = line.shift()!;
      if (nowMs() - one.atMs > 10_000) continue;
      await rest(1_000 / perSecond);
      one.done();
    }
    runs = false;
  };
  return (_, nowMs) => new Promise((done) => { line.push({ atMs: nowMs(), done }); if (!runs) void work(nowMs); });
}

interface Course { readonly population: string; readonly nameOf: (at: number) => string; readonly parts?: Serves; readonly instances?: Serves; readonly perSecond: number; readonly sendS: number; readonly endS: number; readonly processes?: number }
/** Messages at a steady rate, each name that of its one instance, and how each came out. */
async function course(context: TestContext, { population, nameOf, parts, instances, perSecond, sendS, endS, processes = 1 }: Course) {
  context.mock.method(console, "log", () => undefined);
  let temporal: TemporalStandIn;
  const nowMs = (): number => temporal.now - beganMs;
  const counts = { parts: 0, instances: 0, rooms: 0, most: 0 };
  let under = 0;
  const workflow = overQueryService({ getHandle: () => ({ describe: async () => ({}), signal: async () => undefined }) }, async ({ workflowId, args }) => {
    const isPart = workflowId.startsWith("intake-part:");
    counts[isPart ? "parts" : "instances"] += 1;
    under += 1;
    counts.most = Math.max(counts.most, under);
    const left = given.getStore()?.left;
    try {
      const serves = isPart ? parts : instances;
      const won = serves === undefined ? await rest(30) : await Promise.race([serves(workflowId, nowMs), rest(asksFor()).then(() => "deadline"), new Promise<string>((resolve) => { left?.addEventListener("abort", () => { resolve("left"); }); })]);
      if (typeof won === "string") throw Object.assign(new Error(won), { code: 4 });
    } finally { under -= 1; }
    return { answered: isPart ? { puts: 1, entries: (args[0] as readonly Look[]).map(({ name }) => [{ instance: name, life: 1, revision: 1, wait: "W 1 ", name, key: null, vars: null }]) }
      : (args[0] as readonly unknown[]).map(() => ({ kind: "waits", life: 1, revision: 1, waits: [["W 1 ", 1]], accepts: [] })) };
  });
  Object.assign((workflow as unknown as { readonly connection: object }).connection, connection);
  const own = await newProcess(population);
  const all = await Promise.all(Array.from({ length: processes }, async (_, at) => (await newProcess(`${population}-${String(at)}`)).createIntakeActivities({ workflow } as never, true, undefined, (async () => "silent") as never)));
  let turn = 0;
  const next = () => all[turn++ % processes]!;
  temporal = new TemporalStandIn({ now: beganMs, scheduler: inOrder, workflows: intakes as never, activities: inPlaces({ ...own.createIntakeActivities(undefined, true), ...own.createIntakeLocalActivities(), ...own.createRoomLocalActivities(),
    askSilent: async (...args: unknown[]) => { counts.rooms += 1; return await (next().askSilent as unknown as Handler)(...args); }, findReceivers: async (...args: unknown[]) => await (next().findReceivers as unknown as Handler)(...args) } as never,
  { q: 100, s: processes * intakePlaces.searches, [roomQueue("q")]: processes * intakePlaces.rooms }) as never });
  const until = async (ms: number): Promise<void> => {
    void temporal.as("a clock", () => rest(Math.max(1, ms - nowMs())));
    await temporal.settle(() => nowMs() >= ms, { patient: true, limit: 4_000_000 });
  };
  const told: { readonly name: string; readonly fromMs: number; toMs: number | null; outcome: CommandOutcome | null }[] = [];
  const isOpen = (): number => told.filter(({ outcome }) => outcome === null).length;
  for (let at = 0; at < perSecond * sendS; at += 1) {
    await until(at * 1_000 / perSecond);
    const name = nameOf(at);
    const mine = { name, fromMs: nowMs(), toMs: null as number | null, outcome: null as CommandOutcome | null };
    told.push(mine);
    const args: CommandArgs = { population, command: populationPort.decodeCommand("publish", publicationOf(`m-${String(at)}`, name, "nobody")).command, look: { name, vars: [] }, turn: null, search: "s" };
    void temporal.as("a client", async () => {
      await temporal.client().workflow.start("runIntakeCommand", { workflowId: `m-${String(at)}`, taskQueue: "q", args: [args] as never });
      mine.outcome = await temporal.client().workflow.getHandle(`m-${String(at)}`).result() as CommandOutcome;
      mine.toMs = Date.now() - beganMs;
    });
  }
  for (let s = sendS + 30; s <= endS && isOpen() > 0; s += 30) await until(s * 1_000);
  context.mock.restoreAll();
  const times = (prefix = ""): readonly number[] => told.filter(({ name }) => name.startsWith(prefix)).map(({ fromMs, toMs }) => toMs === null ? Infinity : toMs - fromMs).sort((left, right) => left - right);
  const at = (share: number, prefix = ""): number => { const its = times(prefix); return its[Math.max(0, Math.ceil(share * its.length) - 1)]!; };
  const kinds: Record<string, number> = {};
  for (const { outcome } of told) { const kind = outcome === null ? "open" : outcome.code ?? outcome.kind; kinds[kind] = (kinds[kind] ?? 0) + 1; }
  context.diagnostic(JSON.stringify({ kinds, medianMs: at(0.5), p95Ms: at(0.95), maxMs: at(1), counts, endedS: nowMs() / 1_000 }));
  return { temporal, kinds, at, counts, sent: told.length };
}


test("where each part answers after three seconds and many are asked at once, every Message gets through", async (context) => {
  const { kinds, at, sent } = await course(context, { population: "slow-parts", nameOf: (at) => `n-${String(at % 64)}`, parts: async () => { await rest(3_000); }, perSecond: 10, sendS: 90, endS: 300 });
  assert.deepEqual(kinds, { noMatch: sent });
  assert.ok(at(1) <= 60_000, `the slowest took ${String(at(1))} ms`);
});

test("after the instances' Worker stood still for twenty seconds every Message gets through within two minutes, and healthy ones beside them at once", async (context) => {
  const slow = oneByOne(30, 30, 50);
  const { kinds, at, sent } = await course(context, { population: "stood-still", nameOf: (at) => at % 6 === 5 ? `well-${String(at)}` : `i-${String(at)}`, instances: async (to, nowMs) => { await (to.startsWith("well") ? rest(30) : slow(to, nowMs)); }, perSecond: 12, sendS: 90, endS: 300 });
  assert.deepEqual(kinds, { noMatch: sent });
  assert.ok(at(1) <= 120_000, `the slowest took ${String(at(1))} ms`);
  assert.ok(at(0.99, "well") <= 2_000, `the healthy ones took ${String(at(0.99, "well"))} ms`);
});

test("the same holds where four processes share the searches, none of which knows who gave way at another", async (context) => {
  const { kinds, at, sent } = await course(context, { population: "many-processes", nameOf: (at) => `i-${String(at)}`, instances: async () => { await rest(3_000); }, perSecond: 200, sendS: 10, endS: 200, processes: 4 });
  assert.deepEqual(kinds, { noMatch: sent });
  assert.ok(at(1) <= 120_000, `the slowest took ${String(at(1))} ms`);
});

test("with a thousand silent instances each Message hears within forty minutes that its instance does not answer, and never on the word of a short question", async (context) => {
  context.mock.method(console, "log", () => undefined);
  const silent = 1_000;
  const own = await newProcess("thousand");
  const lastMs = new Map<string, number>();
  const workflow = overQueryService({ getHandle: () => ({ describe: async () => ({}) }) }, async ({ workflowId }) => {
    lastMs.set(workflowId, asksFor());
    await rest(asksFor());
    throw Object.assign(new Error("deadline"), { code: 4 });
  });
  Object.assign((workflow as unknown as { readonly connection: object }).connection, connection);
  const asks = own.createIntakeActivities({ workflow } as never, true, undefined, (async () => "silent") as never);
  const told = new Map<string, { readonly atMs: number; readonly kind: string; readonly askedMs: number }>();
  const temporal = new TemporalStandIn({ now: beganMs, scheduler: inOrder, workflows: { ...intakes,
    waits: async () => { let isOver = false; setHandler(defineSignal("intakeRoom"), (word: unknown) => { isOver = true; told.set(workflowInfo().workflowId, { atMs: Date.now() - beganMs, kind: (word as { kind: string }).kind, askedMs: lastMs.get(workflowInfo().workflowId.replace("c-", "I-")) ?? 0 }); }); await condition(() => isOver); } } as never,
  activities: inPlaces({ ...own.createIntakeActivities(undefined, true), ...own.createRoomLocalActivities(), askSilent: asks.askSilent } as never, { q: 1_000, [roomQueue("q")]: intakePlaces.rooms }) as never });
  for (let at = 0; at < silent; at += 1) {
    void temporal.as("a client", async () => {
      await temporal.client().workflow.start("waits", { workflowId: `c-${String(at)}`, taskQueue: "q", args: [] as never });
      await temporal.client().workflow.start("runIntakeRoom", { workflowId: `intake-room:thousand:${String(at)}`, taskQueue: "q", args: [{ instance: `I-${String(at)}`, asksOn: roomQueue("q"), waiting: [[`c-${String(at)}`, 0, false]], silentMs: 0, waitsMs: 0, askedMs: null, pauseMs: 1_000 }] as never });
    });
  }
  void temporal.as("a clock", () => rest(40 * 60_000));
  await temporal.settle(() => temporal.now - beganMs >= 40 * 60_000 || told.size === silent, { patient: true, limit: 6_000_000 });
  context.mock.restoreAll();
  const times = [...told.values()].map(({ atMs }) => atMs / 60_000).sort((left, right) => left - right);
  context.diagnostic(JSON.stringify({ told: told.size, firstMin: times[0], lastMin: times.at(-1) }));
  assert.equal(told.size, silent);
  assert.ok([...told.values()].every(({ kind, atMs }) => kind === "over" && atMs >= 600_000));
  assert.deepEqual([...told.values()].filter(({ askedMs }) => askedMs < 4_900), []);
});
