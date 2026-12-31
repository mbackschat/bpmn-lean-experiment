/**
 * How a reader is led back to the Run that published what it asks for (`earlier-runs.ts`): what of a chain Temporal is
 * asked, how often a closed Run is replayed, and when a Run counts as gone. Temporal is a list of Runs here.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EarlierRunTerms, RunBeginning, RunReads } from "../src/earlier-runs.ts";
import type { PublicationReading } from "../src/process-port.ts";
import type { PublicationPage } from "../src/publication.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { EarlierRuns, RetentionUnreadableError } = await load("earlier-runs") as typeof import("../src/earlier-runs.ts");
const { PageKind } = await load("publication") as typeof import("../src/publication.ts");
const { Reading, currentReading, isSentOnce, sendLimitEpochMs, sendingBefore, sendingFor } = await load("send-limit") as typeof import("../src/send-limit.ts");
const { saysNotFound } = await load("status-detail") as typeof import("../src/status-detail.ts");

const minute = 60_000;
const day = 86_400_000;

interface FakeRun {
  readonly base: number;
  readonly head: number;
  readonly startedAtMs?: number;
}

/**
 * Chains whose inputs commit one revision each, by the Runs that published them, the latest last. An answer holds at most
 * `most` inputs, as one of 192 KiB does.
 */
function temporal(chains: Readonly<Record<string, FakeRun[]>>, most = 292) {
  const asked: string[] = [];
  const state = {
    asked, now: 10 * day, retentionMs: day as number | null | Error, removed: new Set<string>(), broken: new Set<string>(),
    /** The Runs that name another predecessor than the one before them. */
    predecessors: new Map<string, string>(),
    /** Holds each replay of an earlier Run until it is let go. */
    held: null as (() => void)[] | null,
    /** What each replay of an earlier Run is sent under: the end of the time but for its own, the reading, and whether once. */
    replayedUnder: [] as unknown[],
    /** What happens to the chain once its latest Run was named. */
    afterNaming: (): void => undefined,
    count: (what: string) => asked.filter((entry) => entry.startsWith(what)).length,
  };
  const runOf = (workflowId: string, runId: string) => {
    const place = Number(runId.slice(runId.lastIndexOf("#") + 1));
    const runs = chains[workflowId]!;
    return { run: runs[place - 1]!, place, latest: place === runs.length };
  };
  const reads: RunReads = {
    current: async (workflowId) => {
      asked.push(`current ${workflowId}`);
      const latest = `${workflowId}#${String(chains[workflowId]!.length)}`;
      state.afterNaming();
      return latest;
    },
    beginning: async (workflowId, runId): Promise<RunBeginning | null> => {
      asked.push(`beginning ${runId}`);
      if (state.removed.has(runId)) return null;
      const { run, place } = runOf(workflowId, runId);
      return { base: run.base, predecessor: state.predecessors.get(runId) ?? (place === 1 ? null : `${workflowId}#${String(place - 1)}`), startedAtMs: run.startedAtMs ?? 0 };
    },
    page: async (workflowId, runId, after, limit): Promise<PublicationPage> => {
      const { run, latest } = runOf(workflowId, runId);
      asked.push(`${latest ? "head" : "replay"} ${runId} ${String(after)}`);
      if (!latest) state.replayedUnder.push([sendLimitEpochMs(), currentReading(), isSentOnce()]);
      if (!latest && state.held !== null) await new Promise<void>((resolve) => { state.held!.push(resolve); });
      if (state.broken.has(runId) || state.removed.has(runId)) throw new Error(`no Worker replays ${workflowId}`);
      if (after < run.base) return { kind: PageKind.Gap, retainedAfterRevision: run.base };
      const batches = Array.from({ length: Math.min(limit, most, run.head - after) }, (_, index) =>
        ({ commandId: `${workflowId}-${String(after + index + 1)}`, fromRevision: after + index, throughRevision: after + index + 1, transitions: [] }));
      return { kind: PageKind.Available, headRevision: run.head, execution: batches, occurrences: batches };
    },
    retentionMs: async () => {
      asked.push("retention");
      if (state.retentionMs instanceof Error) throw state.retentionMs;
      return state.retentionMs;
    },
  };
  return { ...state, state, reader: (terms: Partial<EarlierRunTerms> = {}) => new EarlierRuns(reads, terms, () => state.now) };
}

/** Lets every promise that can go on do so. */
const settled = (): Promise<void> => new Promise((resolve) => setImmediate(resolve));
const through = (reading: PublicationReading): number | undefined => reading.kind === PageKind.Available ? reading.execution.at(-1)?.throughRevision : undefined;
const reading = { kind: "pending", paused: false };
const paused = { kind: "pending", paused: true };

const threeRuns = { W: [{ base: 0, head: 150 }, { base: 150, head: 180 }, { base: 180, head: 200 }] };

/** Asks as a reader that comes back at once does. */
async function patient(runs: InstanceType<typeof EarlierRuns>, workflowId: string, after: number, limit = 100): Promise<PublicationReading> {
  for (let asked = 0; asked < 5; asked += 1) {
    const told = await runs.read(workflowId, after, limit);
    if (told.kind !== "pending") return told;
    await settled();
  }
  throw new Error(`${workflowId} is still being read`);
}

test("a page of an earlier Run names the head the chain has now, and holds no more inputs than were asked for", async () => {
  const chains = { W: [...threeRuns.W.slice(0, 2), { base: 180, head: 200 }] };
  const server = temporal(chains);
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), reading);
  const first = await patient(runs, "W", 0);
  assert.deepEqual([first.kind === PageKind.Available && first.headRevision, through(first)], [200, 100]);
  chains.W[2] = { base: 180, head: 230 };
  const second = await patient(runs, "W", 100);
  assert.deepEqual([second.kind === PageKind.Available && second.headRevision, through(second)], [230, 150], "the kept part tells no head of its own");
  assert.equal(server.count("replay"), 1, "both pages are cut from one answer");
  assert.equal(through(await patient(runs, "W", 150)), 180);
  assert.equal(through(await patient(runs, "W", 180)), 230, "and the latest Run answers for itself");
});

test("the second reader, and one that comes back much later, need no second replay", async () => {
  const server = temporal(threeRuns);
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), reading);
  server.state.now += 2 * minute;
  await settled();
  for (let reader = 0; reader < 2; reader += 1) assert.equal(through(await runs.read("W", 0, 100)), 100);
  assert.equal(server.count("replay"), 1);
});

test("a reader that waits is answered in its first call", async () => {
  const server = temporal(threeRuns);
  assert.equal(through(await server.reader({ waitMs: 1_000 }).read("W", 0, 100)), 100);
  server.state.held = [];
  assert.deepEqual(await server.reader({ waitMs: 5 }).read("W", 0, 100), reading, "but not without end");
});

test("closed Runs are replayed one at a time, and a part that several ask for is read once", async () => {
  const server = temporal({ V: threeRuns.W, W: threeRuns.W });
  server.state.held = [];
  const runs = server.reader();
  for (const chain of ["V", "W", "V"]) assert.deepEqual(await runs.read(chain, 0, 100), reading);
  assert.equal(server.count("replay"), 1);
  server.state.held.shift()!();
  await settled();
  assert.deepEqual([server.count("replay V"), server.count("replay W")], [1, 1]);
  assert.equal(through(await runs.read("V", 0, 100)), 100);
  assert.deepEqual(await runs.read("W", 0, 100), reading);
});

test("the replay of a closed Run keeps to its own time and not to that of the reader who asked for it first", async () => {
  const server = temporal(threeRuns);
  await sendingBefore(Date.now() + 10_000, () => sendingFor(new Reading(5_000), () => server.reader().read("W", 0, 100)));
  assert.deepEqual(server.state.replayedUnder, [[Infinity, undefined, true]], "an attempt of 10 s would cut off a Run of 14,500 Events each time, which takes up to 13.4");
});

test("a full line takes no more, and only the parts used last are kept", async () => {
  const chains = { U: threeRuns.W, V: threeRuns.W, W: threeRuns.W };
  const full = temporal(chains);
  full.state.held = [];
  const busy = full.reader({ partsWaiting: 1 });
  for (const chain of ["U", "V"]) assert.deepEqual(await busy.read(chain, 0, 100), reading);
  full.state.held.shift()!();
  await settled();
  assert.equal(full.count("replay"), 1, "V was not put in the line and asks again");
  const server = temporal(chains);
  const runs = server.reader({ partsKept: 2 });
  for (const chain of ["U", "V", "U", "W", "U"]) assert.equal(through(await patient(runs, chain, 0, 200)), 150);
  assert.equal(server.count("replay"), 3, "U was used between and stays");
  await patient(runs, "V", 0, 200);
  assert.equal(server.count("replay V"), 2);
});

/** So many chains whose first Run holds `head` inputs, by their names. */
const behind = (count: number, head: number): Record<string, FakeRun[]> =>
  Object.fromEntries(Array.from({ length: count }, (_, index) => [`C${String(index)}`, [{ base: 0, head }, { base: head, head: head + 9 }]]));

test("readers of more chains than parts are kept, who come back in turn, get every page with one replay for each part", async () => {
  const server = temporal(behind(70, 150));
  const runs = server.reader();
  const at = new Map(Array.from({ length: 70 }, (_, index) => [`C${String(index)}`, 0]));
  for (let round = 0; round < 12; round += 1) {
    for (const [chain, after] of at) {
      if (after === 150) continue;
      at.set(chain, through(await runs.read(chain, after, 100)) ?? after);
      await settled();
      server.state.now += 1_000;
    }
  }
  assert.deepEqual([...new Set(at.values())], [150]);
  assert.equal(server.count("replay"), 70);
});

test("a thousand readers whose turn comes later than a part is held for its reader all get their page", async () => {
  const server = temporal(behind(1_000, 90));
  const runs = server.reader();
  const waiting = new Set(Object.keys(behind(1_000, 90)));
  let rounds = 0;
  for (; waiting.size > 0 && rounds < 40; rounds += 1) {
    const from = server.state.now;
    for (const chain of waiting) {
      if (through(await runs.read(chain, 0, 100)) === 90) waiting.delete(chain);
      await settled();
      server.state.now += 2_000;
    }
    // The others whose turn it is, which ask nothing here.
    server.state.now = from + 2_000_000;
  }
  assert.equal(waiting.size, 0, `after ${String(rounds)} rounds`);
  assert.ok(server.count("replay") < 1_600, `${String(server.count("replay"))} replays`);
});

test("parts whose readers do not come back stop the line for a quarter of an hour at most, all of them together", async () => {
  const server = temporal(behind(70, 90));
  const runs = server.reader();
  for (let gone = 0; gone < 64; gone += 1) {
    await runs.read(`C${String(gone)}`, 0, 100);
    await settled();
  }
  const ask = async (chain: string) => {
    const told = await runs.read(chain, 0, 100);
    await settled();
    return through(told);
  };
  for (const chain of ["C64", "C65"]) assert.equal(await ask(chain), undefined);
  server.state.now += 15 * minute - 1;
  for (const chain of ["C64", "C65"]) assert.equal(await ask(chain), undefined);
  assert.equal(server.count("replay"), 64);
  server.state.now += 1;
  await ask("C64");
  for (const chain of ["C64", "C65"]) assert.equal(await ask(chain), 90);
});

test("one reader that comes back after hours lets nobody else wait for hours, and a part nobody comes for shortens the time again", async () => {
  const server = temporal(behind(300, 90));
  const runs = server.reader();
  let next = 0;
  const ask = async (chain: string) => {
    const told = await runs.read(chain, 0, 100);
    await settled();
    return through(told);
  };
  /** 64 readers that do not come back, and how many minutes the next one waits then. */
  const waited = async (): Promise<number> => {
    for (let gone = 0; gone < 64; gone += 1) await ask(`C${String(next += 1)}`);
    const newcomer = `C${String(next += 1)}`;
    for (let minutes = 0; ; minutes += 1) {
      if (await ask(newcomer) === 90) return minutes;
      server.state.now += minute;
    }
  };
  await ask("C0");
  assert.equal(await waited(), 16);
  server.state.now += 6 * 60 * minute;
  assert.equal(await ask("C0"), undefined, "its part is gone");
  assert.equal(await ask("C0"), 90);
  server.state.now += 6 * 60 * minute;
  assert.equal(await waited(), 31);
  server.state.now += 60 * minute;
  assert.equal(await waited(), 16);
});

test("a part is no longer held once a reader of its chain stands at its end, whoever told it", async () => {
  const server = temporal({ V: threeRuns.W, W: threeRuns.W });
  const runs = server.reader({ partsKept: 1 });
  for (const [chain, after] of [["W", 0], ["V", 0]] as const) {
    assert.deepEqual(await runs.read(chain, after, 100), reading);
    await settled();
  }
  assert.equal(server.count("replay V"), 0);
  assert.deepEqual(await runs.read("W", 150, 100), reading, "another process told it the first Run");
  assert.equal(through(await patient(runs, "V", 0)), 100);
});

test("a Run that cannot be read is tried again after a pause that doubles up to five minutes, and stops nobody else", async () => {
  const server = temporal({ V: threeRuns.W, W: threeRuns.W });
  server.broken.add("W#1");
  const runs = server.reader();
  const pauses: number[] = [];
  const toldPaused: (boolean | undefined)[] = [];
  for (let attempt = 0; attempt < 11; attempt += 1) {
    assert.deepEqual(await runs.read("W", 0, 100), reading);
    await settled();
    await assert.rejects(runs.read("W", 0, 100), /no Worker replays W/u, "one reader is told how it failed");
    const from = server.state.now;
    const replays = server.count("replay W");
    toldPaused.push((await runs.read("W", 0, 100) as { paused?: boolean }).paused);
    for (; server.count("replay W") === replays; await runs.read("W", 0, 100)) server.state.now += 500;
    pauses.push((server.state.now - from) / 1_000);
    await settled();
    // The reading that found the pause over began the next one, whose failure is told as well.
    await assert.rejects(runs.read("W", 0, 100), /no Worker replays W/u);
    server.state.now += 10 * minute;
  }
  assert.deepEqual(pauses.slice(0, 6), [1, 4, 16, 64, 256, 300]);
  assert.equal(Math.max(...pauses), 300);
  assert.deepEqual(toldPaused.slice(0, 5), [false, false, false, true, true], "a short pause is no reason to stay away for longer");
  assert.equal(through(await patient(runs, "V", 0)), 100);
  server.broken.clear();
  assert.equal(through(await patient(runs, "W", 0)), 100);
});

test("a Run is taken only where its end meets the beginning of the next one", async () => {
  const server = temporal({ W: [{ base: 0, head: 149 }, { base: 150, head: 200 }] });
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), reading);
  await settled();
  await assert.rejects(runs.read("W", 0, 100), /does not publish the revisions after 0 to 150/u);
  assert.deepEqual(await runs.read("W", 0, 100), reading);
  await assert.rejects(temporal({ W: [{ base: 0, head: 90 }, { base: 90, head: 60 }, { base: 60, head: 70 }] }).reader().read("W", 0, 100), /began after/u);
});

test("the chain may go on in another Run between two questions of one reading", async () => {
  const chains = { W: [{ base: 0, head: 150 }, { base: 150, head: 200 }] };
  const server = temporal(chains);
  const runs = server.reader();
  await runs.read("W", 0, 100);
  await settled();
  chains.W.push({ base: 200, head: 260 });
  const told = await runs.read("W", 100, 100);
  assert.deepEqual([told.kind === PageKind.Available && told.headRevision, through(told)], [260, 150]);
});

test("the head is asked of the Run whose beginning was read, though the chain goes on meanwhile", async () => {
  const chains = { W: [{ base: 0, head: 150 }, { base: 150, head: 200 }] };
  const server = temporal(chains);
  const runs = server.reader();
  await patient(runs, "W", 0);
  server.state.afterNaming = () => { if (chains.W.length === 2) chains.W.push({ base: 200, head: 260 }); };
  const told = await runs.read("W", 100, 100);
  assert.deepEqual([told.kind === PageKind.Available && told.headRevision, through(told)], [200, 150]);
  assert.equal(server.asked.at(-1), "replay W#2 150");
});

test("Runs that published nothing are passed over, and how a Run began is asked once", async () => {
  const server = temporal({ W: [{ base: 0, head: 5 }, { base: 5, head: 5 }, { base: 5, head: 5 }, { base: 5, head: 9 }] });
  const runs = server.reader();
  assert.equal(through(await patient(runs, "W", 0)), 5);
  assert.equal(server.count("replay W#1 0"), 1);
  assert.equal(server.count("replay"), 1);
  assert.equal(server.count("beginning"), 4);
});

test("one reading asks for a bounded number of Runs, and the next one goes on from there", async () => {
  const server = temporal({ W: Array.from({ length: 250 }, (_, index) => ({ base: index, head: index + 1 })) });
  const runs = server.reader();
  for (const total of [101, 201]) {
    assert.deepEqual(await runs.read("W", 0, 100), reading);
    assert.equal(server.count("beginning"), total, "the latest Run's and a hundred each time");
    assert.equal(server.count("replay"), 0);
  }
  assert.equal(through(await patient(runs, "W", 0)), 1);
  assert.equal(server.count("beginning"), 250);
});

test("a Run is gone once Temporal said so twice, a minute apart, and its retention period is over", async () => {
  const server = temporal(threeRuns);
  server.removed.add("W#1");
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), paused);
  server.state.now += minute - 1;
  assert.deepEqual(await runs.read("W", 0, 100), paused);
  server.state.now += 1;
  assert.deepEqual(await runs.read("W", 0, 100), { kind: PageKind.Gap, retainedAfterRevision: 150, headRevision: 200, early: false });
  assert.equal(through(await patient(runs, "W", 150)), 180, "what later Runs hold is still read");
  assert.equal(server.count("replay W#1"), 0);
});

test("a Run that is found again, or that is looked for behind another one first, is not gone", async () => {
  const server = temporal(threeRuns);
  server.removed.add("W#1");
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), paused);
  server.removed.clear();
  assert.equal(through(await patient(runs, "W", 0)), 100);
  server.removed.add("W#1").add("W#2");
  const later = server.reader();
  assert.deepEqual(await later.read("W", 0, 100), paused);
  server.state.now += minute;
  server.removed.delete("W#2");
  assert.deepEqual(await later.read("W", 0, 100), paused, "the first look at W#1 begins now");
});

test("a Run whose successor names another one at the second look is not gone", async () => {
  const chains = { W: [...threeRuns.W] };
  const server = temporal(chains);
  server.removed.add("W#1");
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), paused);
  server.state.now += minute;
  server.state.predecessors.set("W#2", "W#3");
  assert.deepEqual(await runs.read("W", 0, 100), paused);
  assert.equal(server.count("retention"), 0);
});

test("a Run that is gone before its retention period is over is looked for a day", async () => {
  const server = temporal({ W: [threeRuns.W[0]!, { base: 150, head: 200, startedAtMs: 10 * day - 1 }] });
  server.state.retentionMs = 7 * day;
  server.removed.add("W#1");
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), paused);
  for (const ms of [minute, day - minute - 1]) {
    server.state.now += ms;
    assert.deepEqual(await runs.read("W", 0, 100), paused);
  }
  server.state.now += 1;
  assert.deepEqual(await runs.read("W", 0, 100), { kind: PageKind.Gap, retainedAfterRevision: 150, headRevision: 200, early: true });
});

test("without the right to read the retention period a Run that is gone counts as gone after a day, and one reader is told", async () => {
  const server = temporal(threeRuns);
  server.state.retentionMs = Object.assign(new Error("Request unauthorized."), { code: 7 });
  server.removed.add("W#1");
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), paused);
  server.state.now += minute;
  await assert.rejects(runs.read("W", 0, 100), (error: unknown) =>
    error instanceof RetentionUnreadableError && error.cause === server.state.retentionMs && /DescribeNamespace/u.test(error.message));
  for (const ms of [0, day - minute - 1]) {
    server.state.now += ms;
    assert.deepEqual(await runs.read("W", 0, 100), paused);
  }
  server.state.now += 1;
  assert.deepEqual(await runs.read("W", 0, 100), { kind: PageKind.Gap, retainedAfterRevision: 150, headRevision: 200, early: true });
});

test("a Run that is removed after its beginning was read is found gone by its first Event, not by the Query that fails", async () => {
  const server = temporal(threeRuns);
  server.state.held = [];
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), reading);
  server.removed.add("W#1");
  server.state.held.shift()!();
  await settled();
  assert.deepEqual(await runs.read("W", 0, 100), paused);
  server.state.now += minute;
  assert.equal((await runs.read("W", 0, 100)).kind, PageKind.Gap);
});

test("a Run removed before the first look, between the two or after the second leaves out what no reader can reach, and nothing else", async () => {
  const ages = { W: [...threeRuns.W, { base: 200, head: 210 }] };
  for (const [moment, retained] of [["before", [180]], ["between", [180]], ["after", [150, 180]]] as const) {
    const server = temporal(ages);
    const runs = server.reader();
    const gaps: number[] = [];
    server.removed.add("W#1");
    if (moment === "before") server.removed.add("W#2");
    assert.deepEqual(await runs.read("W", 0, 100), paused);
    if (moment === "between") server.removed.add("W#2");
    for (let after = 0; after < 210;) {
      const told = await patient(runs, "W", after).catch(() => null) ?? await runs.read("W", after, 100);
      if (told.kind === "pending") server.state.now += minute;
      else if (told.kind === PageKind.Gap) {
        gaps.push(told.retainedAfterRevision);
        after = told.retainedAfterRevision;
        if (moment === "after") server.removed.add("W#2");
      } else after = through(told)!;
    }
    assert.deepEqual(gaps, retained, moment);
  }
});

test("a gap covers an older Run that Temporal still holds before one that is gone, since only its successor's beginning names it", async () => {
  const server = temporal(threeRuns);
  server.state.removed.add("W#2");
  const runs = server.reader();
  assert.deepEqual(await runs.read("W", 0, 100), paused);
  server.state.now += minute;
  assert.deepEqual(await runs.read("W", 0, 100), { kind: PageKind.Gap, retainedAfterRevision: 180, headRevision: 200, early: false });
  assert.equal(server.count("beginning W#1"), 0);
});

test("only the server's typed detail says that it holds no such Run", () => {
  const field = (number: number, content: Uint8Array): Uint8Array => Buffer.concat([Buffer.of(number << 3 | 2, content.length), content]);
  const status = (code: number, name: string, value?: Uint8Array): Uint8Array => Buffer.concat([Buffer.of(8, code), field(3, Buffer.concat([
    field(1, Buffer.from(`type.googleapis.com/temporal.api.errordetails.v1.${name}`)), ...value === undefined ? [] : [field(2, value)]]))]);
  assert.equal(saysNotFound([status(5, "NotFoundFailure")]), true);
  assert.equal(saysNotFound([status(5, "NotFoundFailure", field(1, Buffer.from("active")))]), true);
  for (const details of [[], ["not found"], [Buffer.of(8, 5)], [status(5, "NamespaceNotFoundFailure")], [status(14, "NotFoundFailure")],
    [status(5, "NotFoundFailure"), status(5, "NotFoundFailure")]]) assert.equal(saysNotFound(details), false);
});
