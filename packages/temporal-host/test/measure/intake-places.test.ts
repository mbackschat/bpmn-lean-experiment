/** PROBE, never merged: what instances that hang cost the healthy ones, with the Worker's true places (rules 7 and 32), over the stand-in for Temporal. Run 53251191758 showed each. */
import assert from "node:assert/strict";
import { AsyncLocalStorage } from "node:async_hooks";
import { test } from "node:test";

import { Context } from "@temporalio/activity";

import type { CommandArgs, CommandOutcome, Look } from "../../src/intake.ts";
import { overQueryService } from "../fixtures/query-service.ts";
import { TemporalStandIn, condition, defineSignal, inOrder, setHandler } from "../temporal-stand-in.ts";
import { keyedPublicationOf, publicationOf } from "./throughput-model.ts";

Object.assign(process.env, { INTAKE_PER_SECOND: "100000" });
const load = (module: string, copy = ""): Promise<unknown> => import(new URL(`../../dist/${module}.js${copy}`, import.meta.url).href);
/** As a Worker process that has just begun: the places and what the rooms may tell belong to the process. */
const newProcess = async (name: string): Promise<typeof import("../../src/intake-activities.ts")> => await load("intake-activities", `?${name}`) as typeof import("../../src/intake-activities.ts");
const workflows = await load("intake-workflows") as typeof import("../../src/intake-workflows.ts");
const { Places } = await newProcess("places");
const { populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const { partId } = await load("intake") as typeof import("../../src/intake.ts");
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

test("with 150 instances and 150 parts that hang, and twenty new ones a second, a healthy Message with a key is through within two seconds, and never more than 120 questions are under way", async (context) => {
  const { createIntakeActivities, createIntakeLocalActivities, createRoomLocalActivities } = await newProcess("crowd");
  let temporal: TemporalStandIn;
  const nowMs = (): number => temporal.now - beganMs;
  const population = "crowded";
  const stuck = new Map(Array.from({ length: 150 }, (_, at) => [partId(population, `stuck-${String(at)}`), `stuck-${String(at)}`]));
  /** A name whose part is none of those that hang. */
  const named = (prefix: string, at: number): string => { for (let more = 0; ; more += 1) { const name = `${prefix}-${String(at)}-${String(more)}`; if (!stuck.has(partId(population, name))) return name; } };
  let [under, most] = [0, 0];
  const asking = new AsyncLocalStorage<AbortSignal>();
  const workflow = overQueryService({ getHandle: () => ({ describe: async () => ({}), signal: async () => undefined }) }, async ({ workflowId, args }) => {
    under += 1;
    most = Math.max(most, under);
    try {
      if (stuck.has(workflowId) || workflowId.startsWith("hangs")) {
        const given = asking.getStore();
        await Promise.race([rest(5_000), new Promise<void>((resolve) => { given?.addEventListener("abort", () => { resolve(); }); })]);
        throw Object.assign(new Error("deadline"), { code: 4 });
      }
      await rest(30);
      if (workflowId.startsWith("intake-part:")) return { answered: { puts: 1, entries: (args[0] as readonly Look[]).map(({ name }) => [{ instance: name, life: 1, revision: 1, wait: "W 1 ", name, key: null, vars: null }]) } };
      return { answered: (args[0] as readonly unknown[]).map(() => ({ kind: "waits", life: 1, revision: 1, waits: [["W 1 ", 1]], accepts: [] })) };
    } finally { under -= 1; }
  });
  Object.assign((workflow as unknown as { readonly connection: object }).connection, { withAbortSignal: async (signal: AbortSignal, call: () => Promise<unknown>) => await asking.run(signal, call) });
  const asks = createIntakeActivities({ workflow } as never, true, undefined, (async () => "away") as never);
  temporal = new TemporalStandIn({ now: beganMs, scheduler: inOrder, workflows: intakes as never, activities: inPlaces(
    { ...createIntakeActivities(undefined, true), ...createIntakeLocalActivities(), ...createRoomLocalActivities(), askSilent: asks.askSilent, findReceivers: asks.findReceivers } as never,
    { q: 100, s: intakePlaces.searches, [roomQueue("q")]: intakePlaces.rooms }) as never });
  const healthy = new Map<string, { readonly fromMs: number; toMs: number | null; outcome: CommandOutcome | null }>();
  const send = (id: string, name: string, key: string | null): void => {
    const mine = { fromMs: nowMs(), toMs: null as number | null, outcome: null as CommandOutcome | null };
    if (key !== null) healthy.set(id, mine);
    const args: CommandArgs = { population, command: populationPort.decodeCommand("publish", key === null ? publicationOf(id, name, "nobody") : keyedPublicationOf(id, name, key)).command, look: { name, vars: [] }, turn: key, search: "s" };
    void temporal.as("a client", async () => {
      const { workflow: client } = temporal.client();
      await client.start("runIntakeCommand", { workflowId: id, taskQueue: "q", args: [args] as never });
      if (key === null) return;
      await client.signalWithStart("runIntakeKey", { workflowId: `intake-key:${population}:${key}`, taskQueue: "q", signal: "intakeWant", signalArgs: [id], args: [{ waiting: [] }] as never });
      mine.outcome = await client.getHandle(id).result() as CommandOutcome;
    });
  };
  const until = async (s: number): Promise<void> => {
    void temporal.as("a clock", () => rest(Math.max(1, s * 1_000 - nowMs())));
    await temporal.settle(() => nowMs() >= s * 1_000, { patient: true, limit: 2_000_000 });
  };
  for (let at = 0; at < 150; at += 1) { send(`to-hanging-${String(at)}`, named("hangs", at), null); send(`to-stuck-${String(at)}`, `stuck-${String(at)}`, null); }
  for (let s = 1, hung = 150; s <= 40; s += 1) {
    await until(s);
    for (const end = hung + 20; hung < end; hung += 1) send(`to-hanging-${String(hung)}`, named("hangs", hung), null);
    if (s > 10) send(`healthy-${String(s)}`, named("well", s), `k-${String(s)}`);
  }
  await until(60);
  const took = [...healthy.values()].map(({ outcome }) => outcome === null ? Infinity : outcome.turnMs + outcome.findMs + outcome.deliverMs);
  assert.ok(most <= 120, `questions under way at once: ${String(most)}`);
  assert.deepEqual([...healthy].filter(([, { outcome }]) => outcome?.kind !== "noMatch").map(([id, { outcome }]) => [id, outcome]), []);
  context.diagnostic(`questions at once ${String(most)}, slowest healthy one ${String(Math.max(...took))} ms`);
  assert.ok(Math.max(...took) <= 2_000, `the healthy ones took ${took.sort((left, right) => left - right).join(" ")} ms`);
});

test("the time of a question begins as it is sent: one that waited for its place and is answered after nearly five seconds is heard", async () => {
  const { createIntakeActivities } = await newProcess("late-place");
  const population = "late-place";
  const workflow = overQueryService({ getHandle: () => ({ describe: async () => ({}), signal: async () => undefined }) }, async ({ workflowId, args }) => {
    if (workflowId.startsWith("intake-part:")) return { answered: { puts: 1, entries: (args[0] as readonly Look[]).map(({ name }) => [{ instance: name, life: 1, revision: 1, wait: "W 1 ", name, key: null, vars: null }]) } };
    await rest(workflowId === "slow" ? 4_800 : 900);
    return { answered: (args[0] as readonly unknown[]).map(() => ({ kind: "waits", life: 1, revision: 1, waits: [["W 1 ", 1]], accepts: [] })) };
  });
  const activities = createIntakeActivities({ workflow } as never, true);
  const find = (name: string) => activities.findReceivers({ population, command: populationPort.decodeCommand("publish", publicationOf("m", name, "nobody")).command, look: { name, vars: [] }, turn: null, search: "s" });
  const hanging = Array.from({ length: 24 }, (_, at) => find(`hangs-${String(at)}`));
  await rest(50);
  assert.equal((await find("slow")).kind, "none");
  await Promise.allSettled(hanging);
});

test("where all answer slowly none is given up before two seconds, and where they answer at once a question that hangs leaves its place after half a second", async () => {
  for (const [usualMs, leastMs, mostMs] of [[1_000, 1_900, 2_300], [5, 400, 800]] as const) {
    const places = new Places(4, 4);
    await Promise.all(Array.from({ length: 4 }, (_, at) => places.with(`usual-${String(at)}`, Date.now() + 5_000, () => rest(usualMs))));
    const fromMs = performance.now();
    const leftMs: number[] = [];
    const hanging = Array.from({ length: 4 }, (_, at) => places.with(`hangs-${String(at)}`, Date.now() + 9_000, () => rest(5_000)).catch(() => { leftMs.push(performance.now() - fromMs); }));
    await places.with("well", Date.now() + 9_000, async () => undefined);
    const gotMs = performance.now() - fromMs;
    assert.ok(gotMs >= leastMs && gotMs <= mostMs, `where others take ${String(usualMs)} ms it waited ${String(gotMs)} ms`);
    assert.equal(leftMs.length, 1, "one alone had to leave");
    await Promise.all(hanging);
  }
});

for (const [rooms, all] of [[1, 1_500], [10, 1_500], [300, 1_500], [1, 4_000]] as const) test(`${String(all)} Messages in ${String(rooms)} rooms hear within two minutes that the wait is over, and no more than the Worker can bear in one second`, async (context) => {
  const { createIntakeActivities, createIntakeLocalActivities, createRoomLocalActivities } = await newProcess(`tells-${String(rooms)}-${String(all)}`);
  const ends: number[] = [];
  const temporal = new TemporalStandIn({ now: beganMs, scheduler: inOrder, workflows: { ...intakes,
    waits: async () => { let isOver = false; setHandler(defineSignal("intakeRoom"), () => { isOver = true; ends.push(Date.now() - beganMs); }); await condition(() => isOver); } } as never,
  activities: { ...createIntakeActivities(undefined, true), ...createIntakeLocalActivities(), ...createRoomLocalActivities(), askSilent: async () => ({ what: "silent", askedForMs: 0 }) } as never });
  const start = (type: string, workflowId: string, args: readonly unknown[]): void => { void temporal.as("a client", async () => { await temporal.client().workflow.start(type, { workflowId, taskQueue: "q", args: args as never }); }); };
  const name = `${String(rooms)}-${String(all)}`;
  for (let at = 0; at < all; at += 1) start("waits", `c-${name}-${String(at)}`, []);
  const each = all / rooms;
  for (let room = 0; room < rooms; room += 1) start("runIntakeRoom", `intake-room:${name}:${String(room)}`, [{ instance: `I-${String(room)}`, waiting: Array.from({ length: each }, (_, at) => [`c-${name}-${String(room * each + at)}`, 0, false]), silentMs: 590_000, waitsMs: 0, askedMs: beganMs, pauseMs: 15_000 }]);
  void temporal.as("a clock", () => rest(170_000));
  await temporal.settle(() => temporal.now - beganMs >= 170_000, { patient: true, limit: 2_000_000 });
  ends.sort((left, right) => left - right);
  context.diagnostic(`last one after ${String((ends.at(-1)! - ends[0]!) / 1_000)} s`);
  const most = Math.max(...ends.map((end, at) => at + 1 - ends.findIndex((other) => other > end - 1_000)));
  assert.equal(ends.length, all);
  assert.ok(ends.at(-1)! - ends[0]! <= 120_000, `the last one heard it ${String((ends.at(-1)! - ends[0]!) / 1_000)} s after the first`);
  assert.ok(most <= Math.max(30, all / 50), `in one second: ${String(most)}`);
});
