/** How a loop shares its places among several lists: which item comes next, and that no silent item, slow list or failing list holds up the others. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { RecoveryHandlerOutcomeKind, RecoveryLoop } from "../dist/index.js";
import type { RecoveryCandidatePage, RecoveryHandlerOutcome, RecoveryLoopRun, RecoveryShares } from "../dist/index.js";
import { ClockedStore, loopOptions } from "./support/lease-stores.ts";
import { movedOnUntilOver, stoppedClock } from "./support/stopped-clock.ts";

/** The lists of the readings, by what they have. */
const kinds = ["news", "unsettled", "again", "histories", "wished", "atRest"] as const;
type Kind = typeof kinds[number];
type Listed = () => readonly number[] | Promise<readonly number[]>;
type Terms = Readonly<{ places?: number; attemptsAtMost?: number; pageSize?: number; retryDelayMs?: number; store?: ClockedStore; confirmStore?: () => Promise<void>; news?: RecoveryShares["listNews"] }>;

const keyOf = (id: number): Uint8Array => Uint8Array.of(id >> 8, id & 255);
const idOf = (key: Uint8Array): number => key[0]! * 256 + key[1]!;
const complete: RecoveryHandlerOutcome = { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
const unsettled: RecoveryHandlerOutcome = { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
const after = async (ms: number): Promise<void> => { await new Promise((resolve) => { setTimeout(resolve, ms); }); };
const range = (first: number, count: number): number[] => Array.from({ length: count }, (_, index) => first + index);

/** A loop with the pauses and deadlines of the readings. */
function loopOver(
  lists: Partial<Record<Kind, Listed>>, handle: (id: number) => Promise<RecoveryHandlerOutcome>,
  { places = 4, attemptsAtMost = 80, pageSize = 1_000, retryDelayMs = 1_000, store = new ClockedStore(), confirmStore, news }: Terms = {},
) {
  const reported: unknown[] = [];
  const list = (kind: Kind) => async () => (await lists[kind]?.() ?? []).map(keyOf) as unknown as RecoveryCandidatePage;
  const shares: RecoveryShares = {
    listNews: news ?? list("news"), listUnsettled: list("unsettled"), listWished: list("wished"), listAtRest: list("atRest"),
    listOthers: [{ list: list("again"), places: Math.max(1, Math.floor(places / 2)) }, { list: list("histories"), places: Math.max(1, Math.floor(places / 4)) }], pageSize, attemptsAtMost,
  };
  const { listCandidateKeys: _, ...options } = loopOptions();
  const loop = new RecoveryLoop(store, {
    ...options, shares, concurrency: places, pollingDelayMs: 250, retryDelayMs, leaseDurationMs: 30_000, itemDeadlineMs: 10_000,
    handle: async ({ itemKey }) => await handle(idOf(itemKey)), reportFailure: (error) => { reported.push(error); }, ...(confirmStore === undefined ? {} : { confirmStore }),
  });
  return { loop, reported, store };
}

type Report = Readonly<{ at: number; run: RecoveryLoopRun; storeFailure: unknown; familyFailure: unknown }>;

/** Lets the loop run for `ms` of stopped time, in steps of `stepMs`, and then ends it. */
async function runFor(context: TestContext, loop: RecoveryLoop, ms: number, stepMs = 10): Promise<readonly Report[]> {
  const controller = new AbortController();
  const began = Date.now();
  const reports: Report[] = [];
  setTimeout(() => { controller.abort(); }, ms);
  await movedOnUntilOver(context, loop.runUntilAborted(controller.signal, (run, storeFailure, familyFailure) => {
    reports.push({ at: Date.now() - began, run, storeFailure: storeFailure?.error ?? null, familyFailure: familyFailure?.error ?? null });
  }), stepMs);
  return reports;
}

for (const kind of kinds) {
  test(`an item that gets no answer holds up no other one of its list: ${kind}`, async (context) => {
    stoppedClock(context);
    const unread = new Set(range(1, 10));
    const readAt = new Map<number, number>();
    // One place, which the silent item has first.
    const { loop } = loopOver({ [kind]: () => [...unread] }, async (id) => {
      if (id === 1) { await after(7_500); return unsettled; }
      readAt.set(id, Date.now());
      unread.delete(id);
      return complete;
    }, { places: 1 });
    await runFor(context, loop, 7_000);
    assert.equal(readAt.size, 9);
    assert.ok(Math.max(...readAt.values()) <= 3_000, `the last one was read after ${String(Math.max(...readAt.values()))} ms`);
  });
}

for (const [places, answerMs] of [[2, 30], [2, 300], [8, 30]] as const) {
  test(`what a list holds back until others have their answer follows without a rest: ${String(places)} places, answers after ${String(answerMs)} ms`, async (context) => {
    stoppedClock(context);
    const store = new ClockedStore();
    const unread = new Set(range(1, 60));
    const underWay = { now: 0, most: 0 };
    let looks = 0;
    const { loop } = loopOver({}, async (id) => {
      underWay.most = Math.max(underWay.most, underWay.now += 1);
      await after(answerMs);
      underWay.now -= 1;
      unread.delete(id);
      return complete;
    }, { places, store, news: async () => {
      looks += 1;
      const [fresh, tried] = [[...unread].filter((id) => store.isNew(keyOf(id))), [...unread].filter((id) => !store.isNew(keyOf(id)))];
      const room = Math.max(0, 3 - tried.length);
      return Object.assign(fresh.slice(0, room).map(keyOf), { holdsBack: room > 0 && fresh.length > room }) as unknown as RecoveryCandidatePage;
    } });
    let lastMs = 0;
    const watch = () => { if (unread.size === 0) lastMs = Date.now(); else setTimeout(watch, 10); };
    watch();
    await runFor(context, loop, 20_000);
    const atOnce = Math.min(places, 3);
    context.diagnostic(`60 after ${String(lastMs)} ms, ${String(underWay.most)} at once, ${String(looks)} looks`);
    assert.equal(unread.size, 0);
    assert.ok(underWay.most <= 3, `${String(underWay.most)} at once`);
    assert.ok(lastMs <= 1.5 * 60 / atOnce * (answerMs + 10) + 500, `${String(lastMs)} ms`);
  });
}

test("a list that holds something back is not asked again and again while nothing is answered", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  let looks = 0;
  const { loop } = loopOver({}, async () => { await after(7_500); return unsettled; }, { places: 2, store, news: async () => {
    looks += 1;
    return Object.assign(range(1, 3).map(keyOf).filter((key) => store.isNew(key)), { holdsBack: true }) as unknown as RecoveryCandidatePage;
  } });
  await runFor(context, loop, 5_000);
  // One for each pause of 250 ms, and one at the beginning.
  assert.ok(looks <= 22, `${String(looks)} looks`);
});

test("one of four claims is for what somebody asks for and one for the lists beside the news in turns", async (context) => {
  stoppedClock(context);
  const read: number[] = [];
  const next: Record<string, number> = { news: 1_000, wished: 2_000, again: 3_000, histories: 4_000 };
  const lists = Object.fromEntries(Object.keys(next).map((kind) => [kind, () => [next[kind]!]]));
  const { loop } = loopOver(lists, async (id) => {
    read.push(id);
    // Each reading is followed by a new one of its kind.
    for (const kind of Object.keys(next)) if (next[kind] === id) next[kind] = id + 1;
    return complete;
  }, { places: 1, pageSize: 1 });
  await runFor(context, loop, 200);
  const kindsRead = read.slice(0, 16).map((id) => ["news", "wished", "again", "histories"][Math.floor(id / 1_000) - 1]);
  assert.deepEqual(kindsRead, range(0, 16).map((index) => ["wished", "news", index % 8 === 2 ? "again" : "histories", "news"][index % 4]));
});

test("the places take in turns the news that became due last and what has waited longest", async (context) => {
  stoppedClock(context);
  const read: number[] = [];
  const { loop } = loopOver({ news: () => range(1, 100) }, async (id) => { read.push(id); await after(100); return complete; });
  await runFor(context, loop, 50);
  assert.deepEqual(read, [100, 1, 99, 2]);
});

test("what has waited longest holds no more than half of the places, however long each of it takes", async (context) => {
  stoppedClock(context);
  let [slow, most] = [0, 0];
  // The later ones are more than are read in this time.
  const { loop } = loopOver({ news: () => [...range(1, 200), ...range(1_000, 300)] }, async (id) => {
    if (id < 1_000) most = Math.max(most, slow += 1);
    await after(id < 1_000 ? 450 : 20);
    if (id < 1_000) slow -= 1;
    return complete;
  }, { pageSize: 500 });
  await runFor(context, loop, 1_000);
  assert.equal(most, 2);
});

test("the news that have waited longest are read though as many come in as are claimed and no attempt lasts until the next claim", async (context) => {
  stoppedClock(context);
  class SlowClaims extends ClockedStore {
    override async claimFirst(input: Parameters<ClockedStore["claimFirst"]>[0]) { await after(30); return await super.claimFirst(input); }
  }
  const store = new SlowClaims();
  const due = new Set(range(1, 300));
  let next = 1_000;
  const tell = () => { due.add(next += 1); if (next < 3_000) setTimeout(tell, 30); };
  setTimeout(tell, 30);
  const { loop } = loopOver({ news: () => [...due].filter((id) => store.isNew(keyOf(id))) }, async (id) => { await after(20); due.delete(id); return complete; }, { store });
  await runFor(context, loop, 40_000);
  assert.deepEqual([...due].filter((id) => id <= 300), []);
});

/** `count` items whose last attempt settled nothing and that are due again. */
async function unsettledStore(count: number): Promise<ClockedStore> {
  const store = new ClockedStore();
  for (const id of range(1, count)) {
    await store.enqueueCandidates({ family: "ordinary-test", candidateKeys: [keyOf(id)] });
    await store.retry((await store.claimFirst({ family: "ordinary-test", itemKeys: [keyOf(id)], firstAttempt: false } as never))!, { retryDelayMs: 0 });
  }
  return store;
}

test("after an outage of ten minutes all that was due is read as soon as by batches, though most of it had a failed question", async (context) => {
  stoppedClock(context);
  const [count, healedAt] = [900, 600_000];
  // The first answer ends the pauses of all, as the readings do with the end of a silence.
  const store = new class extends ClockedStore {
    override async retry(lease: Parameters<ClockedStore["retry"]>[0], { retryDelayMs }: Parameters<ClockedStore["retry"]>[1]) {
      return await super.retry(lease, { retryDelayMs: Date.now() >= healedAt ? retryDelayMs : Math.min(retryDelayMs, healedAt + 100 - Date.now()) });
    }
  }();
  const [due, failed, asked] = [new Set(range(1, count)), new Set<number>(), { now: 0, most: 0 }];
  let lastReadAt = 0;
  const { loop } = loopOver({ news: () => [...due].filter((id) => store.isNew(keyOf(id))), unsettled: () => store.unsettled().map(idOf).slice(0, 32) }, async (id) => {
    const isSilent = Date.now() < healedAt;
    asked.most = Math.max(asked.most, asked.now += 1);
    await after(isSilent ? 7_500 : 100);
    asked.now -= 1;
    if (isSilent) { failed.add(id); return unsettled; }
    due.delete(id);
    lastReadAt = Date.now();
    return complete;
  }, { store });
  await runFor(context, loop, healedAt + 120_000, 100);
  context.diagnostic(`${String(failed.size)} had a failed question, the last was read after ${String(lastReadAt - healedAt)} ms, at most ${String(asked.most)} at once`);
  assert.ok(failed.size > 600);
  assert.equal(due.size, 0);
  // The batches that the readings had before needed 56 seconds.
  assert.ok(lastReadAt - healedAt <= 56_000, `the last one was read after ${String(lastReadAt - healedAt)} ms`);
  assert.ok(asked.most <= 24, `${String(asked.most)} at once`);
});

test("items that had no answer follow one another without a rest while they get theirs, also with no more attempts than places and beside slow lists", async (context) => {
  stoppedClock(context);
  for (const lookMs of [0, 90]) {
    const store = await unsettledStore(200);
    let [underWay, most, read, lastReadAt] = [0, 0, 0, 0];
    const began = Date.now();
    const empty = async () => { if (lookMs > 0) await after(lookMs); return []; };
    const { loop } = loopOver({ news: empty, again: empty, histories: empty, unsettled: () => store.unsettled().map(idOf).slice(0, 32) }, async () => {
      most = Math.max(most, underWay += 1);
      await after(30);
      underWay -= 1;
      read += 1;
      lastReadAt = Date.now() - began;
      return complete;
    }, { store, attemptsAtMost: 4 });
    await runFor(context, loop, 12_000);
    context.diagnostic(`lists that take ${String(lookMs)} ms: the last was read after ${String(lastReadAt)} ms`);
    assert.deepEqual([read, most], [200, 1], `lists that take ${String(lookMs)} ms`);
  }
});

test("an engine that answers nobody is asked about the items that had no answer beside the places alone", async (context) => {
  stoppedClock(context);
  const store = await unsettledStore(200);
  let [underWay, most] = [0, 0];
  const { loop } = loopOver({ unsettled: () => store.unsettled().map(idOf).slice(0, 32) }, async () => { most = Math.max(most, underWay += 1); await after(7_500); underWay -= 1; return unsettled; }, { store });
  await runFor(context, loop, 30_000);
  context.diagnostic(`${String(most)} at once`);
  assert.ok(most <= 9, `${String(most)} at once`);
});

test("the lists beside the news hold no more than their places while news are due, and all of them otherwise", async (context) => {
  stoppedClock(context);
  for (const hasNews of [true, false]) {
    let [underWay, most, next] = [0, 0, 1_000];
    // The page of the news is always full, so there are always more.
    const { loop } = loopOver({ news: () => hasNews ? range(next, 20) : [], again: () => range(1, 500) }, async (id) => {
      if (id >= 1_000) next = Math.max(next, id + 1);
      else most = Math.max(most, underWay += 1);
      await after(id < 1_000 ? 400 : 20);
      if (id < 1_000) underWay -= 1;
      return complete;
    }, { pageSize: 20 });
    await runFor(context, loop, 2_000);
    assert.equal(most, hasNews ? 2 : 4);
  }
});

test("items that fall silent together do not hide that the others get their answers, and then only leave their places", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  const silent = 300;
  const toldAt = new Map<number, number>(range(1, silent).map((id) => [id, 0]));
  const waited: number[] = [];
  let [underWay, most] = [0, 0];
  const { loop } = loopOver({ news: () => [...toldAt.keys()].filter((id) => store.isNew(keyOf(id))), unsettled: () => store.unsettled().map(idOf).slice(0, 8) }, async (id) => {
    most = Math.max(most, underWay += 1);
    await after(id <= silent ? 7_500 : 60);
    underWay -= 1;
    if (id <= silent) return unsettled;
    waited.push(Date.now() - toldAt.get(id)!);
    toldAt.delete(id);
    return complete;
  }, { store });
  let next = 1_000;
  // Ten steps a second.
  const tell = () => { toldAt.set(next += 1, Date.now()); if (next < 1_000 + 600) setTimeout(tell, 100); };
  setTimeout(tell, 100);
  await runFor(context, loop, 61_000);
  waited.sort((left, right) => left - right);
  context.diagnostic(`half ${String(waited[300])}, 95 % ${String(waited[570])}, longest ${String(waited.at(-1))} ms, at most ${String(most)} attempts at once`);
  assert.equal(waited.length, 600);
  assert.ok(waited.at(-1)! <= 3_000, `the longest waited ${String(waited.at(-1))} ms`);
  assert.ok(most <= 80, `${String(most)} attempts at once`);
});

for (const [load, perTick, mostMs] of [["more steps than half of the places can read", 14, 3_000], ["more steps than all places can read", 24, null]] as const) {
  test(`what is told while many silent items are due longest does not wait until each of those was tried: ${load}`, async (context) => {
    stoppedClock(context);
    const store = new ClockedStore();
    const silent = 300;
    const toldAt = new Map<number, number>(range(1, silent).map((id) => [id, 0]));
    const [waited, tried, endsAt] = [[] as number[], new Set<number>(), 40_000];
    const { loop } = loopOver({ news: () => [...toldAt.keys()].filter((id) => store.isNew(keyOf(id))), unsettled: () => store.unsettled().map(idOf).slice(0, 32) }, async (id) => {
      if (id <= silent) { tried.add(id); await after(7_500); return unsettled; }
      await after(100);
      if (Date.now() <= endsAt) waited.push(Date.now() - toldAt.get(id)!);
      toldAt.delete(id);
      return complete;
    }, { store });
    let next = 1_000;
    // A page of the engine's list tells several at a time.
    const tell = () => { for (let count = 0; count < perTick; count += 1) toldAt.set(next += 1, Date.now()); setTimeout(tell, 500); };
    setTimeout(tell, 500);
    // The loop waits for its silent attempts once it is stopped, and that is no wait of the others.
    let waiting: readonly number[] = [];
    setTimeout(() => { waiting = [...toldAt].filter(([id]) => id > silent).map(([, at]) => endsAt - at); }, endsAt);
    await runFor(context, loop, endsAt);
    const longest = Math.max(...waited, ...waiting);
    context.diagnostic(`${String(waited.length)} read, the longest waited ${String(longest)} ms; ${String(tried.size)} silent ones were tried`);
    if (mostMs !== null) assert.ok(longest <= mostMs, `the longest waited ${String(longest)} ms`);
    // Four places read 40 a second where none is silent.
    else assert.ok(waited.length >= 40 * 40 * 6 / 7, `${String(waited.length)} were read`);
    assert.ok(tried.size >= 30, `only ${String(tried.size)} silent ones were tried`);
  });
}

/** The pages of the product: each goes on behind the last item of the one before and begins anew at the end. */
function pagesOf(due: () => readonly number[], size: number): () => readonly number[] {
  let place = 0;
  return () => {
    const all = due().toSorted((left, right) => left - right);
    const page = [...all.filter((id) => id > place), ...all.filter((id) => id <= place)].slice(0, size);
    place = page.at(-1) ?? place;
    return page.toSorted((left, right) => left - right);
  };
}

test("a full page of which only silent items are left does not hold up what is due behind it", async (context) => {
  stoppedClock(context);
  // The times of the database as a trial measured them.
  const store = new class extends ClockedStore {
    override async claimFirst(input: Parameters<ClockedStore["claimFirst"]>[0]) { await after(4); return await super.claimFirst(input); }
    override async complete(...[lease, apply]: Parameters<ClockedStore["complete"]>) { await after(15); return await super.complete(lease, apply); }
  }();
  const [silent, fellSilentAt, seconds] = [300, 2_000, 50];
  const due = new Set<number>();
  const underWay = new Set<number>();
  let [told, read, twice] = [0, 0, 0];
  // Spread over the keys, while the silent ones have the first of them. 600 are always due.
  const tell = (count: number): void => { for (let index = 0; index < count; index += 1) due.add(1_000 + (told += 1) * 7_919 % 60_000); };
  const keep = (): void => { tell(Math.max(0, 600 - [...due].filter((id) => id > silent).length)); setTimeout(keep, 100); };
  keep();
  // With 300 more there are more than one page has.
  setTimeout(() => { for (const id of range(1, silent)) due.add(id); tell(300); }, fellSilentAt);
  const loops = range(0, 2).map(() => loopOver({
    news: pagesOf(() => [...due].filter((id) => store.isNew(keyOf(id))), 1_000), unsettled: () => store.unsettled().map(idOf).slice(0, 32),
  }, async (id) => {
    if (underWay.has(id)) twice += 1;
    underWay.add(id);
    await after(id <= silent ? 7_500 : 68);
    underWay.delete(id);
    if (id <= silent) return unsettled;
    if (!due.delete(id)) twice += 1;
    if (Date.now() >= fellSilentAt && Date.now() < fellSilentAt + seconds * 1_000) read += 1;
    return complete;
  }, { store }).loop);
  const both = { runUntilAborted: async (...terms: Parameters<RecoveryLoop["runUntilAborted"]>) => { await Promise.all(loops.map(async (loop) => { await loop.runUntilAborted(...terms); })); } };
  await runFor(context, both as RecoveryLoop, fellSilentAt + seconds * 1_000, 12);
  context.diagnostic(`${(read / seconds).toFixed(1)} a second were read beside ${String(silent)} silent ones`);
  // Where the page is not full they are 66 a second.
  assert.ok(read / seconds >= 66 * 6 / 7, `${(read / seconds).toFixed(1)} a second`);
  assert.equal(twice, 0, "an item was under way twice or read twice");
});

for (const kind of ["news", "again", "histories"] as const) {
  test(`a page that is given up for the next one passes over no item: ${kind}`, async (context) => {
    stoppedClock(context);
    const store = new ClockedStore();
    const [silent, others] = [range(1, 60), range(1_000, 100)];
    const [due, tried, readAt] = [new Set([...silent, ...others]), new Map<number, number>(), new Map<number, number>()];
    const { loop } = loopOver({ [kind]: pagesOf(() => [...due].filter((id) => store.isNew(keyOf(id))), 50) }, async (id) => {
      tried.set(id, (tried.get(id) ?? 0) + 1);
      await after(id < 1_000 ? 7_500 : 60);
      if (id < 1_000) return unsettled;
      readAt.set(id, Date.now());
      due.delete(id);
      return complete;
    }, { store, pageSize: 50 });
    await runFor(context, loop, 90_000);
    context.diagnostic(`the last was read after ${String(Math.max(...readAt.values()))} ms, and ${String(tried.size)} were tried`);
    assert.equal(readAt.size, others.length);
    assert.ok(Math.max(...readAt.values()) <= 10_000, `the last was read after ${String(Math.max(...readAt.values()))} ms`);
    assert.deepEqual([tried.size, Math.max(...tried.values())], [silent.length + others.length, 1]);
  });
}

test("a full page is kept while others of it get their answers, however many of its items are silent", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  const due = new Set([...range(1, 300), ...range(1_000, 1_500)]);
  const pages = pagesOf(() => [...due].filter((id) => store.isNew(keyOf(id))), 1_000);
  let [looks, read] = [0, 0];
  const { loop } = loopOver({ news: () => { looks += 1; return pages(); } }, async (id) => {
    await after(id <= 300 ? 7_500 : 60);
    if (id <= 300) return unsettled;
    read += 1;
    due.delete(id);
    return complete;
  }, { store });
  await runFor(context, loop, 9_000);
  context.diagnostic(`${String(read)} read, ${String(looks)} looks`);
  assert.ok(read >= 400 && read < 700, `${String(read)} read`);
  assert.equal(looks, 1);
});

test("a full page is kept while its items are only seldom claimed", async (context) => {
  stoppedClock(context);
  const due = new Set(range(1, 1_500));
  const pages = pagesOf(() => [...due], 1_000);
  const news = new Set(range(2_000, 200));
  let [looks, read] = [0, 0];
  const { loop } = loopOver({ news: () => [...news], again: () => { looks += 1; return pages(); } }, async (id) => {
    await after(400);
    if (!news.delete(id)) read += 1;
    due.delete(id);
    return complete;
  }, { places: 1 });
  await runFor(context, loop, 30_000);
  assert.ok(read >= 10 && read < 40, `${String(read)} read`);
  assert.equal(looks, 1);
});

test("what is told while a full page has silent items alone is in one of the next pages", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  const due = new Set(range(1, 300));
  let readAt = Infinity;
  const { loop } = loopOver({ news: pagesOf(() => [...due].filter((id) => store.isNew(keyOf(id))), 100) }, async (id) => {
    if (id <= 300) { await after(7_500); return unsettled; }
    await after(60);
    readAt = Date.now();
    due.delete(id);
    return complete;
  }, { store, pageSize: 100 });
  setTimeout(() => { due.add(9_000); }, 1_000);
  await runFor(context, loop, 20_000);
  context.diagnostic(`read after ${String(readAt - 1_000)} ms`);
  assert.ok(readAt - 1_000 <= 5_000, `read after ${String(readAt - 1_000)} ms`);
});

test("while the engine answers nobody the list is asked for its next page ever more rarely", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  const pages = pagesOf(() => range(1, 30_000).filter((id) => store.isNew(keyOf(id))), 1_000);
  const askedAt: number[] = [];
  let [underWay, most] = [0, 0];
  const { loop } = loopOver({ news: () => { askedAt.push(Date.now()); return pages(); } }, async () => {
    most = Math.max(most, underWay += 1);
    await after(7_500);
    underWay -= 1;
    return unsettled;
  }, { store });
  await runFor(context, loop, 120_000, 50);
  const [first, second] = [askedAt.filter((at) => at < 60_000).length, askedAt.filter((at) => at >= 60_000).length];
  context.diagnostic(`asked ${String(first)} times in the first minute and ${String(second)} times in the second, at most ${String(most)} items at once`);
  assert.ok(first <= 16 && second <= 13, `${String(first)} and ${String(second)} times`);
  assert.ok(most <= 24, `${String(most)} at once`);
});

for (const [answerMs, differsMs, places, atOnce] of [[1_000, 0, 4, 9], [7_000, 0, 4, 14], [2_000, 1_000, 1, 3], [3_000, 2_000, 4, 11]] as const) {
  test(`an engine that is slow for all keeps its page until that is used up: ${String(places)} places, answers after ${String(answerMs)} to ${String(answerMs + differsMs)} ms`, async (context) => {
    stoppedClock(context);
    const store = new ClockedStore();
    const due = new Set(range(1, 3_000));
    const pages = pagesOf(() => [...due].filter((id) => store.isNew(keyOf(id))), 1_000);
    const looksAt: number[] = [];
    let [underWay, most] = [0, 0];
    const { loop } = loopOver({ news: () => { looksAt.push(Date.now()); return pages(); } }, async (id) => {
      most = Math.max(most, underWay += 1);
      await after(answerMs + id * 37 % 11 / 10 * differsMs);
      underWay -= 1;
      due.delete(id);
      return complete;
    }, { store, places });
    await runFor(context, loop, 60_000);
    context.diagnostic(`looks at ${looksAt.join(", ")} ms, at most ${String(most)} at once, ${String(3_000 - due.size)} read`);
    // Until the first answer nobody can know that it only comes late.
    assert.deepEqual(looksAt.filter((at) => at > answerMs + differsMs), []);
    assert.ok(looksAt.length <= 4, `${String(looksAt.length)} looks at the list`);
    assert.ok(most <= atOnce, `${String(most)} at once`);
  });
}

test("an engine that answers late to everything loses no answer and is asked about nine at once at most", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  const read = new Map<number, number>();
  let [underWay, most, next] = [0, 0, 1];
  const { loop } = loopOver({ news: () => range(next, 50).filter((id) => store.isNew(keyOf(id)) && !read.has(id)) }, async (id) => {
    most = Math.max(most, underWay += 1);
    await after(1_000);
    underWay -= 1;
    read.set(id, (read.get(id) ?? 0) + 1);
    while (read.has(next)) next += 1;
    return complete;
  }, { store });
  await runFor(context, loop, 30_000);
  assert.ok(most <= 9, `${String(most)} at once`);
  assert.ok(read.size >= 200, `${String(read.size)} answers in 30 seconds`);
  assert.ok([...read.values()].every((times) => times === 1), "none is asked for again");
});

test("while the engine answers nobody hardly more is asked than twice as many as there are places", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  let [underWay, most] = [0, 0];
  const { loop } = loopOver({ news: () => range(1, 200).filter((id) => store.isNew(keyOf(id))), unsettled: () => store.unsettled().map(idOf).slice(0, 8) }, async () => {
    most = Math.max(most, underWay += 1);
    await after(7_500);
    underWay -= 1;
    return unsettled;
  }, { store });
  await runFor(context, loop, 60_000);
  context.diagnostic(`${String(most)} at once`);
  assert.ok(most <= 24, `${String(most)} at once`);
});

test("with as many attempts allowed as there are places no more are ever under way, and items that had no answer have one of them", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  const silent = new Set(range(1, 40));
  let [underWay, most, silentUnderWay, mostSilent, next] = [0, 0, 0, 0, 1_000];
  for (const id of silent) {
    await store.enqueueCandidates({ family: "ordinary-test", candidateKeys: [keyOf(id)] });
    await store.retry((await store.claimFirst({ family: "ordinary-test", itemKeys: [keyOf(id)], firstAttempt: false } as never))!, { retryDelayMs: 0 });
  }
  const { loop } = loopOver({ news: () => range(next, 20), unsettled: () => store.unsettled().map(idOf).slice(0, 8) }, async (id) => {
    most = Math.max(most, underWay += 1);
    if (silent.has(id)) mostSilent = Math.max(mostSilent, silentUnderWay += 1);
    await after(silent.has(id) ? 7_500 : 60);
    underWay -= 1;
    if (silent.has(id)) { silentUnderWay -= 1; return unsettled; }
    next = Math.max(next, id + 1);
    return complete;
  }, { store, attemptsAtMost: 4 });
  await runFor(context, loop, 30_000);
  assert.deepEqual([most, mostSilent], [4, 1]);
  assert.ok(next > 1_000 + 800, `${String(next - 1_000)} others were read`);
});

for (const broken of kinds) {
  test(`a list that fails, and one that is slow, stops its own items alone: ${broken}`, async (context) => {
    stoppedClock(context);
    for (const how of ["fails", "slow"] as const) {
      const failure = new Error("canceling statement due to statement timeout");
      const askedAt: number[] = [];
      const read = new Map<Kind, number>();
      const lists = Object.fromEntries(kinds.map((kind, index) => [kind, async () => {
        if (kind === broken) {
          askedAt.push(Date.now());
          await after(how === "slow" ? 5_000 : 10);
          throw failure;
        }
        return [index * 1_000 + 1 + (read.get(kind) ?? 0)];
      }]));
      let [confirmed, lastReadAt, longestGap] = [0, Date.now(), 0];
      const { loop, reported } = loopOver(lists, async (id) => {
        const kind = kinds[Math.floor(id / 1_000)]!;
        read.set(kind, (read.get(kind) ?? 0) + 1);
        [longestGap, lastReadAt] = [Math.max(longestGap, Date.now() - lastReadAt), Date.now()];
        await after(20);
        return complete;
      }, { pageSize: 1, confirmStore: async () => { confirmed += 1; } });
      const reports = await runFor(context, loop, 20_000);
      // Nothing is ever at rest while the other lists have items.
      for (const kind of kinds) if (kind !== broken && kind !== "atRest") assert.ok(read.get(kind)! > 50, `${kind} was read ${String(read.get(kind))} times while ${broken} ${how}`);
      assert.ok(longestGap <= 300, `nothing was read for ${String(longestGap)} ms while ${broken} ${how}`);
      assert.ok(reported.length > 0 || broken === "atRest" && askedAt.length === 0);
      assert.equal(confirmed, reported.length, "the store is asked after each failure");
      const pauses = askedAt.slice(1).map((at, index) => at - askedAt[index]! - (how === "slow" ? 5_000 : 10));
      pauses.slice(0, 4).forEach((pause, index) => assert.ok(Math.abs(pause - Math.min(5_000, 1_000 * 2 ** index)) <= 600, `${broken} ${how}: pauses ${String(pauses)}`));
      const isTold = !["wished", "atRest"].includes(broken);
      assert.equal(reports.at(-1)!.familyFailure, isTold ? failure : null);
    }
  });
}

for (const slow of ["news", "histories", "wished", "rows of the news"] as const) {
  test(`an item that was read while a slow list was looked at is not read again, and the looks have a rest between them: ${slow}`, async (context) => {
    stoppedClock(context);
    for (const lookMs of [150, 300, 600]) {
      const store = new class extends ClockedStore {
        override async enqueueCandidates(input: Parameters<ClockedStore["enqueueCandidates"]>[0]) {
          if (slow === "rows of the news") await after(lookMs);
          return await super.enqueueCandidates(input);
        }
      }();
      const [due, asked] = [new Set<number>(), new Map<number, number>()];
      const looks: { began: number; ended: number }[] = [];
      let next = 0;
      const tell = () => { due.add(next += 1); if (next < 600) setTimeout(tell, 30); };
      setTimeout(tell, 30);
      const isNew = (id: number) => store.isNew(keyOf(id));
      const slowly = async (found: readonly number[]) => {
        const began = Date.now();
        await after(lookMs);
        looks.push({ began, ended: Date.now() });
        return found;
      };
      const lists: Partial<Record<Kind, Listed>> = {
        news: { "news": async () => await slowly([...due].filter(isNew)), "histories": () => [], "wished": () => [...due].filter(isNew), "rows of the news": () => [...due].filter(isNew) }[slow],
        // Neither of these two leaves out what is under way.
        ...(slow === "histories" || slow === "wished" ? { [slow]: async () => await slowly([...due]) } : {}),
      };
      const { loop } = loopOver(lists, async (id) => { asked.set(id, (asked.get(id) ?? 0) + 1); await after(60); due.delete(id); return complete; }, { store });
      await runFor(context, loop, 25_000);
      const how = `${slow}, ${String(lookMs)} ms`;
      assert.equal(asked.size, 600, how);
      assert.deepEqual([...asked].filter(([, times]) => times > 1), [], how);
      if (slow === "news" || slow === "histories") {
        for (const [index, { began }] of looks.slice(1).entries()) assert.ok(began - looks[index]!.ended >= 250, `${how}: a look began ${String(began - looks[index]!.ended)} ms after the last one`);
        assert.equal(store.size, 0, `${how}: an item that was read has no row any more`);
      }
    }
  });
}

test("the items at hand are taken while their list is looked at anew", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  let [looks, lastReadAt, longestGap] = [0, 0, 0];
  const { loop } = loopOver({ news: async () => {
    const found = range(1, 400).filter((id) => store.isNew(keyOf(id)));
    if ((looks += 1) > 1) await after(90);
    return found;
  } }, async () => {
    [longestGap, lastReadAt] = [Math.max(longestGap, Date.now() - lastReadAt), Date.now()];
    await after(10);
    return complete;
  }, { store, places: 1 });
  await runFor(context, loop, 2_000);
  assert.ok(looks >= 3);
  assert.equal(longestGap, 10);
});

test("lists that are all slow, as beside a backup, cost the news hardly a claim", async (context) => {
  stoppedClock(context);
  for (const lookMs of [20, 90, 110]) {
    const store = new ClockedStore();
    const toldAt = new Map<number, number>();
    const waited: number[] = [];
    let next = 0;
    const tell = () => { toldAt.set(next += 1, Date.now()); if (next < 1_000) setTimeout(tell, 30); };
    setTimeout(tell, 30);
    const { loop } = loopOver(Object.fromEntries(kinds.map((kind) => [kind, async () => {
      const found = kind === "news" ? [...toldAt.keys()].filter((id) => store.isNew(keyOf(id))) : [];
      await after(lookMs);
      return found;
    }])), async (id) => { await after(60); waited.push(Date.now() - toldAt.get(id)!); toldAt.delete(id); return complete; }, { store });
    await runFor(context, loop, 31_000);
    waited.sort((left, right) => left - right);
    context.diagnostic(`${String(lookMs)} ms: ${String(waited.length)} read, half waited ${String(waited[waited.length >> 1])}, longest ${String(waited.at(-1))} ms`);
    assert.ok(waited.length >= 950, `${String(waited.length)} of 1,000 were read with looks of ${String(lookMs)} ms`);
  }
});

test("a list that works again is told as working, and a store that is none to work with is told at once", async (context) => {
  stoppedClock(context);
  const gone = new Error("connect ECONNREFUSED");
  let asked = 0;
  const { loop } = loopOver({ again: () => { asked += 1; if (asked === 1) throw gone; return []; } }, async () => complete);
  const reports = await runFor(context, loop, 3_000);
  assert.deepEqual([reports[0]!.familyFailure, reports.at(-1)!.familyFailure, reports.every(({ storeFailure }) => storeFailure === null)], [gone, null, true]);

  const { loop: lost } = loopOver({ news: () => { throw gone; } }, async () => complete, { confirmStore: async () => { throw gone; } });
  const [first] = await runFor(context, lost, 1_000);
  assert.deepEqual([first!.storeFailure, first!.run.errors], [gone, 1]);
  assert.ok(first!.at < 50);
});

test("the items asked for are read in the order of the asking and before the news, also one that no list has", async (context) => {
  stoppedClock(context);
  const asked = [770, 9];
  const read: number[] = [];
  const news = new Set(range(1, 8));
  const { loop } = loopOver({ news: () => [...news], wished: () => asked }, async (id) => {
    read.push(id);
    news.delete(id);
    if (asked.includes(id)) asked.splice(asked.indexOf(id), 1);
    return complete;
  }, { places: 1 });
  await runFor(context, loop, 100);
  assert.deepEqual(read, [770, 1, 2, 3, 9, 4, 5, 6, 7, 8]);
});

test("an item that is still asked for after its reading has its next turn after the others, never twice in a row, and with a pause where nothing else is due", async (context) => {
  stoppedClock(context);
  const asked = [201, 202, 203];
  const read: number[] = [];
  let news = 1;
  const { loop } = loopOver({ news: () => news <= 20 ? [news] : [], wished: () => asked }, async (id) => {
    read.push(id);
    if (id === news) news += 1;
    // Only 201 has more to read than one reading takes.
    if (id === 202 || id === 203) asked.splice(asked.indexOf(id), 1);
    return complete;
  }, { places: 1, pageSize: 1 });
  await runFor(context, loop, 1_000);
  assert.deepEqual(read.slice(0, 16), [201, 1, 2, 3, 202, 4, 5, 6, 203, 7, 8, 9, 201, 10, 11, 12]);
  assert.ok(read.slice(0, 26).every((id, index) => id !== read[index - 1]), "no two readings of one item in a row");
  const rest = read.slice(read.indexOf(20) + 1);
  assert.ok(rest.length >= 2 && rest.length <= 5 && rest.every((id) => id === 201), `${String(rest)} in the second in which nothing else was due`);
});

test("an item asked for whose reading failed, or is under way elsewhere, keeps no other one asked for waiting", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  await store.enqueueCandidates({ family: "ordinary-test", candidateKeys: [keyOf(7)] });
  await store.claimFirst({ family: "ordinary-test", itemKeys: [keyOf(7)], firstAttempt: false } as never);
  const asked = [7, 10, 9];
  const read: number[] = [];
  const { loop } = loopOver({ wished: () => asked }, async (id) => {
    read.push(id);
    if (id === 10) return unsettled;
    asked.splice(asked.indexOf(id), 1);
    return complete;
  }, { store, places: 1 });
  await runFor(context, loop, 800);
  assert.deepEqual(read, [10, 9]);
});

test("the items for a loop at rest are read after all that is due, one for each time that they are named", async (context) => {
  stoppedClock(context);
  const named = [[8, 9], [9], []];
  const due = new Set([1, 2]);
  const read: number[] = [];
  const { loop } = loopOver({ news: () => [...due], atRest: () => named.shift() ?? [] }, async (id) => { read.push(id); due.delete(id); return complete; }, { places: 1 });
  await runFor(context, loop, 1_000);
  assert.deepEqual(read, [1, 2, 8, 9]);
});

test("a loop that is stopped takes no more, waits for what is under way, and tells all that it did", async (context) => {
  stoppedClock(context);
  const store = new ClockedStore();
  let [begun, ended] = [0, 0];
  const { loop } = loopOver({ news: () => range(1, 100).filter((id) => store.isNew(keyOf(id))) }, async () => { begun += 1; await after(300); ended += 1; return complete; }, { store });
  const reports = await runFor(context, loop, 1_000);
  assert.equal(ended, begun);
  const sum = (field: keyof RecoveryLoopRun) => reports.reduce((total, { run }) => total + run[field], 0);
  assert.deepEqual([sum("claimed"), sum("completed")], [begun, begun]);
  assert.ok(reports.length >= 3, "it tells what it does as it goes");
});

test("what the observer throws ends the loop once its attempts are over", async (context) => {
  stoppedClock(context);
  const failure = new Error("observer failure");
  let ended = 0;
  const { loop } = loopOver({ news: () => [1, 2] }, async () => { await after(1_000); ended += 1; return complete; });
  const running = loop.runUntilAborted(new AbortController().signal, () => { throw failure; });
  await assert.rejects(movedOnUntilOver(context, running, 10), failure);
  assert.equal(ended, 2);
});
