/** PROBE, never merged: many instances that hang, one that answers its room and no Message, and one that was reset, over the stand-in for Temporal. Each was first a finding of a cold reading of version 7. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Asked, CommandArgs, CommandOutcome, Found, HeldEntry, Look } from "../../src/intake.ts";
import { overQueryService } from "../fixtures/query-service.ts";
import { TemporalStandIn, inOrder } from "../temporal-stand-in.ts";
import { paid, publicationOf } from "./throughput-model.ts";

Object.assign(process.env, { INTAKE_PER_SECOND: "100000" });
const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const workflows = await load("intake-workflows") as typeof import("../../src/intake-workflows.ts");
const { createIntakeActivities, createRoomLocalActivities } = await load("intake-activities") as typeof import("../../src/intake-activities.ts");
const { populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");
const { partId } = await load("intake") as typeof import("../../src/intake.ts");

const minute = 60_000;
const beganMs = 1_800_000_000_000;
const rest = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });
type Say = "answers" | "hangs" | "refuses";
const waitsOf = (asks: readonly unknown[]) => asks.map(() => ({ kind: "waits", life: 1, revision: 1, waits: [["W 1 ", 1]], accepts: [] }));

/** Each Message name is that of the one instance that waits for it. `says` tells how an instance takes a question at a time, `real` whether it is a Message's and of which command. */
function world(population: string, says: (instance: string, atMs: number, real: readonly string[]) => Say, why: (atMs: number) => Asked | "unasked" = () => "silent") {
  let temporal: TemporalStandIn;
  const nowMs = (): number => temporal.now - beganMs;
  const counts = { searches: 0, asked: 0 };
  const workflow = overQueryService({ getHandle: () => ({ describe: async () => ({}), signal: async () => undefined }) }, async ({ workflowId, args }) => {
    if (workflowId.startsWith("intake-part:")) return { answered: { puts: 1, entries: (args[0] as readonly Look[]).map(({ name }) => [{ instance: name, life: 1, revision: 1, wait: "W 1 ", name, key: null, vars: null }]) } };
    counts.asked += 1;
    const asks = args[0] as readonly (readonly [name: string, publication: { readonly commandId?: string }])[];
    const say = says(workflowId, nowMs(), asks.map(([, publication]) => JSON.stringify(publication)));
    if (say === "hangs") { await rest(5_000); throw Object.assign(new Error("deadline"), { code: 4 }); }
    if (say === "refuses") throw Object.assign(new Error("busy"), { code: 8 });
    return { answered: waitsOf(asks) };
  });
  const asks = createIntakeActivities({ workflow } as never, true, undefined, (async () => why(nowMs())) as never);
  temporal = new TemporalStandIn({ now: beganMs, scheduler: inOrder, workflows: Object.fromEntries(Object.entries(workflows).filter(([name]) => name.startsWith("runIntake"))) as never,
    activities: { ...createIntakeActivities(undefined, true), ...createRoomLocalActivities(), askSilent: asks.askSilent, findReceivers: async (args: CommandArgs) => { counts.searches += 1; return await asks.findReceivers(args); } } as never });
  const told = new Map<string, { readonly fromMs: number; toMs: number | null; outcome: CommandOutcome | null }>();
  return {
    temporal, counts, told, nowMs,
    send: (command: string, to: string): void => {
      const mine = { fromMs: nowMs(), toMs: null as number | null, outcome: null as CommandOutcome | null };
      told.set(command, mine);
      const args: CommandArgs = { population, command: populationPort.decodeCommand("publish", publicationOf(command, to, "nobody")).command, look: { name: to, vars: [] }, turn: null, search: "s" };
      void temporal.as("a client", async () => {
        await temporal.client().workflow.start("runIntakeCommand", { workflowId: command, taskQueue: "q", args: [args] as never });
        mine.outcome = await temporal.client().workflow.getHandle(command).result() as CommandOutcome;
        mine.toMs = Date.now() - beganMs;
      });
    },
    until: async (min: number): Promise<void> => {
      void temporal.as("a clock", () => rest(Math.max(1, min * minute - nowMs())));
      await temporal.settle(() => nowMs() >= min * minute, { patient: true, limit: 2_000_000 });
    },
    kinds: (prefix = ""): Readonly<Record<string, number>> => {
      const kinds: Record<string, number> = {};
      for (const [id, { outcome }] of told) if (id.startsWith(prefix)) { const kind = outcome === null ? "open" : outcome.code ?? outcome.kind; kinds[kind] = (kinds[kind] ?? 0) + 1; }
      return kinds;
    },
    runsOf: (prefix: string): readonly number[] => [...temporal.executions].filter(([id]) => id.startsWith(prefix)).flatMap(([, runs]) => runs.map(({ info }) => info.historyLength)),
    fine: (): void => { for (const [id, runs] of temporal.executions) for (const run of runs) assert.equal(run.taskFailure, null, `no Workflow Task of ${id} fails`); },
  };
}

/** One search for a name whose Workflows answer by `serve`, with the Signals it sent. */
async function search(population: string, serve: (id: string, asked: number) => unknown): Promise<{ readonly found: Found; readonly signals: readonly (readonly [to: string, name: string, told: unknown])[] }> {
  const signals: (readonly [string, string, unknown])[] = [];
  const counts = new Map<string, number>();
  const workflow = overQueryService({ getHandle: (id: string) => ({ describe: async () => ({}), signal: async (signal: { readonly name: string }, told: unknown) => { signals.push([id, signal.name, told]); } }) }, async ({ workflowId }) => {
    counts.set(workflowId, (counts.get(workflowId) ?? 0) + 1);
    return { answered: serve(workflowId, counts.get(workflowId)!) };
  });
  const found = await createIntakeActivities({ workflow } as never, true).findReceivers({ population, command: populationPort.decodeCommand("publish", publicationOf("m", paid, "nobody")).command, look: { name: paid, vars: [] }, turn: null, search: "s" });
  return { found, signals };
}
const entryOf = (instance: string, wait: string, revision: number): HeldEntry => ({ instance, life: 1, revision, wait, name: paid, key: null, vars: null });

test("an instance that was reset in Temporal holds up nobody: its own answer decides, and it is asked to say its entries anew", async () => {
  const { found, signals } = await search("was-reset", (id) => id === "R" ? [{ kind: "waits", life: 1, revision: 5, waits: [], accepts: [] }] : { puts: 2, entries: [[entryOf("R", "W 2 ", 9)]] });
  assert.equal(found.kind, "none");
  assert.ok(found.effort.questions <= 2);
  assert.deepEqual(signals, [["R", "intakeRenew", { life: 1, revision: 9 }]]);
});
test("a wait that a reset instance has after all is found although its part holds a later entry", async () => {
  const { found } = await search("was-reset-and-waits", (id) => id === "R" ? [{ kind: "waits", life: 1, revision: 5, waits: [["W 1 ", 3]], accepts: [["W 1 ", {}, {}], ["W 1 ", {}, {}]] }] : { puts: 2, entries: [[entryOf("R", "W 1 ", 9)]] });
  assert.equal(found.kind, "several");
});

test("nobody is called absent before two looks agree, also where the first one showed somebody who does not accept", async () => {
  let looks = 0;
  const { found } = await search("one-refuses-beside", (id) => {
    if (id === partId("one-refuses-beside", paid)) return { children: { bit: 32, ids: ["first-half", "second-half"] } };
    if (id === "first-half") { looks += 1; return { puts: looks > 1 ? 2 : 1, entries: [[entryOf("N", "W 1 ", 1)]] }; }
    if (id === "second-half") return { puts: looks > 1 ? 3 : 2, entries: [looks > 1 ? [entryOf("B", "W 1 ", 1)] : []] };
    return [{ kind: "waits", life: 1, revision: 1, waits: [["W 1 ", 1]], accepts: id === "B" ? [["W 1 ", {}, {}], ["W 1 ", {}, {}]] : [] }];
  });
  assert.equal(found.kind, "several");
});

test("with more than 50 parts at most one look more is made", async () => {
  const [halves, population] = [64, "many-parts"];
  let looks = 0;
  const childrenOf = (from: number, to: number): unknown => ({ children: { bit: 32 + Math.log2(halves) - Math.log2(to - from), ids: [[from, (from + to) / 2], [(from + to) / 2, to]].map(([low, high]) => `range-${String(low)}-${String(high)}`) } });
  const { found } = await search(population, (id) => {
    if (id === partId(population, paid)) return childrenOf(0, halves);
    const [low, high] = id.split("-").slice(1).map(Number) as [number, number];
    if (high - low > 1) return childrenOf(low, high);
    looks += 1;
    return { puts: looks, entries: [[]] };
  });
  assert.deepEqual([found.kind, looks], ["none", 2 * halves]);
});

const kinds = ["looks", "asks", "rooms"] as const;
type Kind = (typeof kinds)[number];
for (const [one, other, third] of [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]].map((order) => order.map((at) => kinds[at]!) as [Kind, Kind, Kind])) {
  test(`with 60 questions that hang of the kind ${one} and then 60 of the kind ${other}, one of the kind ${third} is answered at once`, async () => {
    const population = `starve-${one}-${other}`;
    let release = (): void => undefined;
    const released = new Promise<void>((resolve) => { release = resolve; });
    let crowded = (): void => undefined;
    const isCrowded = new Promise<void>((resolve) => { crowded = resolve; });
    const under = { looks: 0, asks: 0, rooms: 0 };
    const hangs = async (kind: Kind): Promise<never> => { under[kind] += 1; await released; throw Object.assign(new Error("deadline"), { code: 4 }); };
    /** The names by the part that holds them: a part hangs as a whole. */
    const byPart = new Map<string, string>();
    for (let at = 0; byPart.size < 121; at += 1) { const name = `${population}-${third}-${String(at)}`; if (!byPart.has(partId(population, name))) byPart.set(partId(population, name), name); }
    const names = [...byPart.values()];
    const [hangingParts, hangingInstances, well] = [new Set(names.slice(0, 60)), names.slice(60, 120), names[120]!];
    const workflow = overQueryService({ getHandle: () => ({ describe: async () => ({}), signal: async () => undefined }) }, async ({ workflowId, args }) => {
      const name = byPart.get(workflowId);
      if (name !== undefined) {
        if (hangingParts.has(name)) return await hangs("looks");
        // The one that must get through holds its part's place until the others have all that they can get.
        if (name === well && third === "asks") await isCrowded;
        return { answered: { puts: 1, entries: (args[0] as readonly Look[]).map(() => name === well && third === "looks" ? [] : [{ instance: name, life: 1, revision: 1, wait: "W 1 ", name, key: null, vars: null }]) } };
      }
      const asks = args[0] as readonly unknown[];
      if (workflowId.startsWith("room-")) return await hangs("rooms");
      if (workflowId !== well) return await hangs("asks");
      return { answered: waitsOf(asks) };
    });
    const activities = createIntakeActivities({ workflow } as never, true, undefined, (async () => "silent") as never);
    const find = (name: string): Promise<Found> => activities.findReceivers({ population, command: populationPort.decodeCommand("publish", publicationOf("m", name, "nobody")).command, look: { name, vars: [] }, turn: null, search: "s" });
    const fills: Readonly<Record<Kind, () => Promise<unknown>[]>> = {
      looks: () => [...hangingParts].map((name) => find(name)),
      asks: () => hangingInstances.map((name) => find(name)),
      rooms: () => Array.from({ length: 60 }, (_, at) => activities.askSilent(`room-${String(at)}`, false)),
    };
    // A look that comes late answers nobody's question here, so the one that must get through begins before them where it needs a part first.
    const early = third === "asks" ? find(well) : null;
    await rest(5);
    const hanging: Promise<unknown>[] = [];
    for (const kind of [one, other]) { hanging.push(...fills[kind]()); await rest(50); }
    const beganMs = Date.now();
    crowded();
    const answer = early ?? (third === "looks" ? find(well) : activities.askSilent(well, false).then(({ what }) => ({ kind: what })));
    const word = await Promise.race([answer, rest(1_000).then(() => "no answer in a second")]);
    const tookMs = Date.now() - beganMs;
    release();
    await Promise.allSettled(hanging);
    assert.deepEqual(typeof word === "object" ? word.kind : word, third === "rooms" ? "back" : "none");
    assert.ok(tookMs < 500, `it took ${String(tookMs)} ms`);
    assert.ok(under[one] >= 16, `all places of ${one} were full: ${String(under[one])}`);
  });
}

test("150 instances that hang in each question keep no healthy Message waiting", async () => {
  const all = world("crowd-of-hanging", (instance, ms) => instance.startsWith("hangs") && ms < 16 * minute ? "hangs" : "answers");
  for (let at = 0; at < 150; at += 1) all.send(`to-hanging-${String(at)}`, `hangs-${String(at)}`);
  for (let s = 60; s < 300; s += 10) { await all.until(s / 60); all.send(`healthy-${String(s)}`, `well-${String(s)}`); }
  await all.until(5.5);
  assert.deepEqual(all.kinds("healthy-"), { noMatch: 24 });
  const longest = Math.max(...[...all.told].filter(([id]) => id.startsWith("healthy-")).map(([, { fromMs, toMs }]) => (toMs ?? Infinity) - fromMs));
  assert.ok(longest <= 2_000, `the longest of the healthy ones took ${String(longest)} ms`);
  await all.until(16);
  assert.deepEqual(all.kinds("to-hanging-"), { "no-answer": 150 }, "and each of the others hears so in its time");
  // Whoever still hung would keep its place in this process, and the next test without one.
  await all.until(19);
  all.fine();
});

test("time in which the room had no place to ask from counts for nobody", async () => {
  const all = world("no-place", () => "refuses", (ms) => ms < 15 * minute ? "unasked" : "silent");
  all.send("one", "X");
  await all.until(24);
  assert.deepEqual(all.kinds(), { open: 1 });
  await all.until(27);
  assert.deepEqual(all.kinds(), { "no-answer": 1 });
  all.fine();
});

for (const needsS of [20, 70, 600]) test(`whoever sends during a stop waits for an instance that was silent before it and needs ${String(needsS)} s after it`, async () => {
  const back = 72.5 * minute;
  const all = world(`stopped-${String(needsS)}`, (_, ms) => ms >= back + needsS * 1_000 ? "answers" : "refuses", (ms) => ms < 12 * minute ? "silent" : ms < back ? "away" : "waits");
  all.send("before", "X");
  await all.until(20);
  for (let at = 0; at < 5; at += 1) all.send(`during-${String(at)}`, "X");
  await all.until(85);
  assert.deepEqual([all.kinds("before"), all.kinds("during")], [{ "no-answer": 1 }, { noMatch: 5 }]);
  all.fine();
});

test("the time in which a Worker that is cut off still counts as there goes back to nothing, and does not merely stand still", async () => {
  // As run 53248305136 showed a paused Worker: silent from 10 s to 150 s, and only then unserved. Later the instance itself is broken.
  const all = world("cut-off", () => "refuses", (ms) => ms < 2.5 * minute || ms >= 8 * minute ? "silent" : "away");
  all.send("waits", "X");
  // With 140 s kept from before it would be refused after 15.7 minutes.
  await all.until(17.5);
  assert.deepEqual(all.kinds(), { open: 1 });
  await all.until(19.5);
  assert.deepEqual(all.kinds(), { "no-answer": 1 });
  all.fine();
});

test("20 commands at an instance that answers its room and never a Message are refused after ten minutes, with few questions", async () => {
  const all = world("answers-its-room", (_, _ms, real) => real.length > 0 ? "hangs" : "answers");
  for (let at = 0; at < 20; at += 1) all.send(`c-${String(at)}`, "X");
  await all.until(9);
  assert.deepEqual(all.kinds(), { open: 20 });
  await all.until(13);
  assert.deepEqual(all.kinds(), { "no-answer": 20 });
  assert.ok(all.counts.searches <= 80, `searches: ${String(all.counts.searches)}`);
  all.fine();
});

test("a Message that alone gets no answer is refused after about ten minutes, and those beside it go on", async () => {
  const all = world("one-bad-message", (_, _ms, real) => real.some((text) => text.includes("bad")) ? "hangs" : "answers");
  all.send("bad", "X");
  for (let s = 15; s < 900; s += 15) { await all.until(s / 60); all.send(`good-${String(s)}`, "X"); }
  await all.until(17);
  assert.deepEqual([all.kinds("bad"), all.kinds("good-")], [{ "no-answer": 1 }, { noMatch: 59 }]);
  const { fromMs, toMs } = all.told.get("bad")!;
  assert.ok((toMs ?? Infinity) - fromMs >= 9 * minute && (toMs ?? Infinity) - fromMs <= 16 * minute, `the bad one took ${String(((toMs ?? Infinity) - fromMs) / minute)} min`);
  const took = [...all.told].filter(([id]) => id.startsWith("good-")).map(([, good]) => (good.toMs ?? Infinity) - good.fromMs).sort((left, right) => left - right);
  assert.ok(took.at(-1)! <= 75_000, `the longest good one took ${String(took.at(-1)! / 1_000)} s`);
  all.fine();
});

test("a room that tells 2,000 commands changes its Run on the way, and each hears it once", async () => {
  const all = world("many-go-back", (_, ms) => ms > 3 * minute ? "answers" : "refuses");
  for (let at = 0; at < 2_000; at += 1) all.send(`c-${String(at)}`, "X");
  await all.until(9);
  assert.deepEqual(all.kinds(), { noMatch: 2_000 });
  // The first one took all 2,000 as they came.
  const [, ...telling] = all.runsOf("intake-room:");
  assert.ok(telling.length >= 4 && Math.max(...telling) <= 800, `Events of the Runs that told them: ${telling.join(" ")}`);
  all.fine();
});

test("when the wait is over all hear it within two minutes, and never more than a few dozen in one second, since each has its last steps then", async () => {
  const all = world("many-give-up", () => "refuses");
  for (let at = 0; at < 300; at += 1) all.send(`c-${String(at)}`, "X");
  await all.until(13);
  assert.deepEqual(all.kinds(), { "no-answer": 300 });
  const ends = [...all.told.values()].map(({ toMs }) => toMs ?? Infinity).sort((left, right) => left - right);
  assert.ok(ends.at(-1)! - ends[0]! <= 2 * minute);
  const most = Math.max(...ends.map((end, at) => ends.filter((other, before) => before <= at && other > end - 1_000).length));
  assert.ok(most <= 30, `in one second: ${String(most)}`);
  all.fine();
});

test("a room takes 4,000 commands, and one more comes again after a minute", async () => {
  const all = world("full-room", (_, ms) => ms > 1.5 * minute ? "answers" : "refuses");
  const waiting = Array.from({ length: 4_000 }, (_, at) => [`gone-${String(at)}`, 0, false] as const);
  void all.temporal.as("a client", async () => { await all.temporal.client().workflow.start("runIntakeRoom", { workflowId: "intake-room:full-room:X", taskQueue: "q", args: [{ instance: "X", waiting, silentMs: 0, waitsMs: 0, askedMs: null, pauseMs: 1_000 }] as never }); });
  await all.until(0.2);
  all.send("one-more", "X");
  await all.until(1);
  assert.deepEqual(all.kinds(), { open: 1 });
  assert.ok(all.temporal.run("one-more")!.signaled.some(({ name, args }) => name === "intakeRoom" && (args[0] as { readonly kind: string }).kind === "full"));
});
