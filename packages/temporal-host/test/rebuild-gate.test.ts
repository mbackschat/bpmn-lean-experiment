/** The order and the ends of the turns in which a Worker rebuilds Runs (`rebuild-gate.ts`), by a clock of the test's own. */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import type { Attempt, Leave } from "../src/rebuild-gate.ts";
import { deadlined, looping, manyDates } from "./fixtures/missed-dates.ts";

const { GateEvent, GivenBack, RebuildGate } = await import(new URL("../dist/rebuild-gate.js", import.meta.url).href) as typeof import("../src/rebuild-gate.ts");

const taskMs = 30_000;
const settled = async (): Promise<void> => { for (let turn = 0; turn < 20; turn += 1) await Promise.resolve(); };

/** What the server says of a Run's Workflow Task. */
type Said = Attempt | null | "fails" | "hangs";

/** A gate and what happens at it; `said` holds what the server says of each Run, whose clock is this one's and `skewMs`. */
function gate(context: TestContext, skewMs = 0) {
  let now = 1_000;
  context.mock.timers.enable({ apis: ["setTimeout"] });
  context.mock.method(performance, "now", () => now);
  const stopping = new AbortController();
  const log: string[] = [];
  const said = new Map<string, Said>();
  const leaves = new Map<string, Leave>();
  const at = new RebuildGate(stopping.signal, (event, { runId }, cause) => { log.push(`${runId} ${event}${cause === undefined ? "" : `: ${(cause as Error).message}`}`); });
  const attempt = (number = 1, agoMs = 0): Attempt => ({ number, startedMs: now + skewMs - agoMs });
  const asked = (runId: string): Promise<Attempt | null> => {
    const word = said.get(runId)!;
    if (word === "hangs") return new Promise(() => undefined);
    return word === "fails" ? Promise.reject(new Error("no right")) : Promise.resolve(word);
  };
  const come = async (runId: string, word: Said | undefined = said.get(runId)): Promise<void> => {
    said.set(runId, word === undefined ? attempt() : word);
    at.enter({ workflowId: `W-${runId}`, runId, taskMs, attempt: () => asked(runId) }).then(
      (leave) => { leaves.set(runId, leave); },
      (error: unknown) => { log.push(`${runId} ${error instanceof GivenBack ? "fails as given back" : "fails"}`); });
    await settled();
  };
  const leave = async (runId: string, answered = true): Promise<void> => { leaves.get(runId)!(answered); await settled(); };
  const tick = async (ms: number): Promise<void> => { now += ms; context.mock.timers.tick(ms); await settled(); };
  return { at, stopping, said, attempt, come, leave, tick, now: () => now, heard: (): readonly string[] => log.splice(0) };
}

test("one passes at a time, in the order in which they came", async (context) => {
  const { come, leave, heard } = gate(context);
  for (const runId of ["a", "b", "c"]) await come(runId);
  assert.deepEqual(heard(), ["a passed", "b waits", "c waits"]);
  await leave("a");
  await leave("a", false);
  assert.deepEqual(heard(), ["a left", "b passed"], "a turn ends once");
  await leave("b");
  await leave("c");
  await come("d");
  assert.deepEqual(heard(), ["b left", "c passed", "c left", "d passed"]);
});

test("one whose attempt is over goes back without a turn, and its next attempt stands where it stood", async (context) => {
  const { said, attempt, come, leave, heard } = gate(context);
  for (const runId of ["a", "b", "c", "d", "e"]) await come(runId);
  said.set("b", attempt(2));
  // Events that came meanwhile begin the count anew.
  said.set("c", { ...attempt(1), startedMs: attempt(1).startedMs + 1 });
  heard();
  await leave("a");
  assert.deepEqual(heard(), ["a left", "b given back", "b fails as given back", "c given back", "c fails as given back", "d passed"]);
  await come("c");
  await come("b");
  await leave("d");
  assert.deepEqual(heard(), ["c waits", "b waits", "d left", "b passed"], "in the order in which they came first");
});

for (const skewMs of [0, 3_600_000, -3_600_000]) {
  test(`a Task with less time left than the last rebuild took gets no turn, once, with a server's clock ${String(skewMs)} ms ahead`, async (context) => {
    const { attempt, come, leave, tick, heard } = gate(context, skewMs);
    await come("a");
    await come("b");
    await tick(4_000);
    await leave("a");
    await come("c", attempt(1, 19_000));
    await come("d", attempt(1, 19_000));
    await come("late", attempt(4, 19_000));
    await tick(5_000);
    heard();
    await leave("b");
    assert.deepEqual(heard(), ["b left", "c passed"], "it has 6 s left, and the last one took 5");
    await tick(2_000);
    await leave("c", false);
    assert.deepEqual(heard(), ["c left", "d given back", "d fails as given back", "late passed"], "4 s are not enough, and a late attempt has more time than the first ones");
    await come("d", attempt(2, 29_000));
    await leave("late", false);
    assert.deepEqual(heard(), ["d waits", "late left", "d passed"], "no error about the time keeps a Run out for good");
  });
}

test("a Task of which the server does not say when it began has the time from when it came here, as its Run came or as its turn does", async (context) => {
  const { said, come, leave, tick, heard } = gate(context);
  await come("a");
  await come("early", "fails");
  await come("known");
  await tick(20_000);
  await come("late", "fails");
  said.set("known", "fails");
  await tick(8_000);
  await leave("a", false);
  await tick(3_000);
  heard();
  await leave("early", false);
  assert.deepEqual(heard(), ["early left", "known given back", "known fails as given back", "late passed"], "one came 31 s ago, and the other has 19 s left");
});

test("one that once had too little time gets the next turn whatever its time, but none once its Task is over by the gate's clock", async (context) => {
  const { said, attempt, come, leave, tick, heard } = gate(context);
  await come("a");
  await come("before");
  await come("known", "fails");
  said.set("before", attempt(2));
  await tick(25_000);
  heard();
  await leave("a");
  assert.deepEqual(heard(), ["a left", "before given back", "before fails as given back", "known given back", "known fails as given back"], "5 s are less than the last one took");
  await come("b");
  await come("before", attempt(2));
  await come("known");
  await tick(4_000);
  await leave("b", false);
  await tick(28_000);
  heard();
  await leave("before");
  assert.deepEqual(heard(), ["before left", "known given back", "known fails as given back"], "it came 32 s ago");
});

test("a Run for which the server does not say keeps its turn, and the first such answer is told", async (context) => {
  const { said, attempt, come, leave, heard } = gate(context);
  await come("a");
  await come("b", null);
  await come("c", "fails");
  await come("d");
  said.set("b", attempt(2));
  said.set("c", attempt(2));
  said.set("d", "fails");
  assert.deepEqual(heard(), ["a passed", "b waits", "c waits", "c unanswered: no right", "d waits"]);
  await leave("a");
  await leave("b");
  await leave("c");
  assert.deepEqual(heard(), ["a left", "b passed", "b left", "c passed", "c left", "d passed"]);
});

test("a server that does not answer holds the turn for two seconds at most", async (context) => {
  const { said, come, leave, tick, heard } = gate(context);
  await come("a");
  await come("b");
  await come("c", "hangs");
  said.set("b", "hangs");
  await leave("a");
  assert.deepEqual(heard(), ["a passed", "b waits", "c waits", "a left"]);
  await tick(2_000);
  assert.deepEqual(heard(), ["c unanswered: no answer within 2000 ms", "b passed"]);
  await leave("b");
  assert.deepEqual(heard(), ["b left", "c passed"], "it was asked as it came");
});

test("a Query alone that waited longer than its asker is refused", async (context) => {
  const { come, leave, tick, heard } = gate(context);
  await come("a");
  await come("early", null);
  await tick(25_000);
  await come("late", null);
  await tick(5_001);
  assert.deepEqual(heard(), ["a passed", "early waits", "late waits", "a opened over it", "early given back", "early fails as given back", "late passed"]);
  await leave("late");
});

test("a Run whose turns are in vain goes behind all that had fewer, so it keeps nobody from ending", async (context) => {
  const { attempt, come, leave, heard, tick } = gate(context);
  for (const runId of ["never", "a", "b", "c"]) await come(runId);
  heard();
  await tick(taskMs - 1);
  for (const runId of ["a", "b", "c"]) await come(`${runId}2`);
  heard();
  await tick(1);
  assert.deepEqual(heard(), ["never opened over it", "a passed"], "its turn lasts as long as a Task at most, and it works on beside the others");
  await come("never", attempt(2));
  await come("later");
  const order = ["a"];
  await leave("a");
  for (let turn = 0; turn < 8; turn += 1) {
    const passed = heard().filter((line) => line.endsWith("passed")).map((line) => line.split(" ")[0]!);
    order.push(...passed);
    for (const runId of passed) await leave(runId);
  }
  assert.equal(order.at(-1), "never");
  assert.ok(order.includes("later"), order.join());
});

test("a Run that was rebuilt in time and dropped from memory comes as a new one", async (context) => {
  const { come, leave, heard } = gate(context);
  for (let time = 0; time < 3; time += 1) {
    await come("often");
    await leave("often");
  }
  await come("a");
  await come("often");
  await come("new");
  heard();
  await leave("a");
  assert.deepEqual(heard(), ["a left", "often passed"]);
});

test("a Worker that stops turns the line away at once, also while the server is asked, and lets nobody in", async (context) => {
  const { stopping, said, come, leave, tick, heard } = gate(context);
  for (const runId of ["a", "b", "c"]) await come(runId);
  said.set("b", "hangs");
  await leave("a");
  heard();
  stopping.abort();
  await settled();
  assert.deepEqual(heard(), ["b turned away", "c turned away", "b fails as given back", "c fails as given back"]);
  await come("d");
  await tick(2_000);
  assert.deepEqual(heard(), ["d turned away", "d fails as given back"]);
});

test("an instance awaits its turn until its second one was in vain", async (context) => {
  const { at, come, leave, tick } = gate(context);
  const awaits = (runId: string): boolean => at.awaits(`W-${runId}`);
  await come("a");
  await come("b");
  assert.deepEqual(["a", "b", "nobody"].map(awaits), [true, true, false]);
  await leave("a");
  assert.equal(awaits("a"), false, "it is rebuilt");
  await leave("b", false);
  await tick(taskMs);
  assert.equal(awaits("b"), true, "its next Task is on its way");
  await tick(1);
  assert.equal(awaits("b"), false, "it had its turn, so it may be broken");
  await come("c");
  await come("d", null);
  await tick(taskMs + 1);
  await leave("c");
  await tick(10 * taskMs);
  assert.equal(awaits("d"), true, "it had no turn yet, and a look asks many others before it asks this one again");
  await tick(11 * taskMs);
  assert.equal(awaits("d"), false, "nobody asked for ten minutes");
  await come("b");
  assert.equal(awaits("b"), true);
  await leave("b", false);
  assert.equal(awaits("b"), false);
  await come("a");
  await come("b");
  assert.equal(awaits("b"), false, "it may be broken");
});

test("an instance over which the gate was opened awaits nothing any more, though its turn may never end", async (context) => {
  const { at, attempt, come, leave, tick } = gate(context);
  await come("a");
  await come("b");
  await tick(taskMs - 1);
  assert.equal(at.awaits("W-a"), true);
  await tick(1);
  assert.deepEqual([at.awaits("W-a"), at.awaits("W-b")], [false, true]);
  await tick(1_000);
  await leave("a");
  await come("a", attempt(2));
  assert.equal(at.awaits("W-a"), false, "it may take as long again");
  await leave("b");
  await leave("a");
  await come("a");
  assert.equal(at.awaits("W-a"), true, "it was rebuilt in time");
});

/**
 * When each of a crowd of Runs is rebuilt, `null` for never: `first` at once, each of so many ms of the Worker's one thread, and later
 * one of `newcomer.costMs` every `newcomer.everyMs`. The server begins the next attempt once a Task's time ran out, and gives it more
 * time from the fourth on; of a Task that was given back early it learns at once for the first attempt alone. It `answers` the gate or not.
 */
async function rebuilt(context: TestContext, first: readonly number[], untilMs: number, newcomer?: Readonly<{ costMs: number; everyMs: number }>, answers = true): Promise<readonly (number | null)[]> {
  const { said, come, leave, tick, now, heard } = gate(context);
  interface Run { readonly id: string; readonly costMs: number; attempt: Attempt; held: Attempt; leftMs: number; homeMs: number | null }
  const runs = new Map<string, Run>();
  const [working, away] = [new Set<Run>(), new Set<Run>()];
  const endMs = ({ attempt: { number, startedMs } }: Run): number => startedMs + (number <= 3 ? taskMs : taskMs + 5_000 * 2 ** (number - 4));
  const next = (run: Run, startedMs: number): void => { run.attempt = { number: run.attempt.number + 1, startedMs }; said.set(run.id, answers ? run.attempt : "fails"); };
  const comes = (run: Run): Promise<void> => { run.held = run.attempt; return come(run.id, answers ? run.attempt : "fails"); };
  const born = (costMs: number): Promise<void> => {
    const attempt = { number: 1, startedMs: now() };
    const run: Run = { id: String(runs.size), costMs, attempt, held: attempt, leftMs: costMs, homeMs: null };
    runs.set(run.id, run);
    return comes(run);
  };
  const [fromMs, stepMs] = [now(), 200];
  for (const costMs of first) await born(costMs);
  for (let time = stepMs; time <= untilMs; time += stepMs) {
    for (let lines = heard(); lines.length > 0; lines = heard()) {
      for (const [id, event] of lines.map((line) => line.split(/ (.*)/u) as [string, string])) {
        const run = runs.get(id)!;
        if (event === GateEvent.Passed) { run.leftMs = run.costMs; working.add(run); }
        if (event !== GateEvent.GivenBack) continue;
        away.add(run);
        if (run.held === run.attempt && run.attempt.number === 1) next(run, now());
      }
      for (const run of away) if (run.held !== run.attempt) { away.delete(run); await comes(run); }
    }
    const share = stepMs / working.size;
    await tick(stepMs);
    for (const run of runs.values()) if (run.homeMs === null && now() >= endMs(run)) next(run, endMs(run));
    for (const run of away) if (run.held !== run.attempt) { away.delete(run); await comes(run); }
    for (const run of working) {
      if ((run.leftMs -= share) > 0) continue;
      working.delete(run);
      const inTime = run.held === run.attempt;
      if (inTime) run.homeMs = now() - fromMs;
      await leave(run.id);
      if (!inTime) await comes(run);
    }
    if (newcomer !== undefined && time % newcomer.everyMs === 0) await born(newcomer.costMs);
  }
  return [...runs.values()].map(({ homeMs }) => homeMs);
}
const lastOf = (homeMs: readonly (number | null)[]): number => Math.max(...homeMs.map((at) => at ?? Infinity));

test("no Run starves among newcomers", async (context) => {
  await context.test("twelve of 5.6 s and a new one every 7 s", async (inner) => {
    const last = lastOf((await rebuilt(inner, Array<number>(12).fill(5_600), 400_000, { costMs: 5_600, everyMs: 7_000 })).slice(0, 12));
    assert.ok(last <= 210_000, String(last));
  });
  await context.test("six of 17 s and a new one every 20 s", async (inner) => {
    const last = lastOf((await rebuilt(inner, Array<number>(6).fill(17_000), 600_000, { costMs: 17_000, everyMs: 20_000 })).slice(0, 6));
    assert.ok(last <= 360_000, String(last));
  });
});

test("twelve get home about as fast where the server says nothing of their Tasks", async (context) => {
  const last = lastOf(await rebuilt(context, Array<number>(12).fill(5_600), 600_000, undefined, false));
  assert.ok(last <= 130_000, String(last));
});

test("one that takes longer than its Task may costs eleven good ones little, and gets home once the server gives it the time", async (context) => {
  const [long, ...good] = await rebuilt(context, [40_000, ...Array<number>(11).fill(5_600)], 600_000);
  const last = lastOf(good);
  assert.ok(last <= 160_000, String(last));
  assert.ok(long !== null && long! > last && long! <= 300_000, String(long));
});

test("the engine takes each model that `rebuild-gate.temporal-test.ts` runs", async () => {
  for (const model of [looping(), looping(true), manyDates(1), deadlined(1)]) await model;
});
