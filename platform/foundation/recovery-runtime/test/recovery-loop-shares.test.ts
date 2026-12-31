/** Which of the waiting items a loop takes next: the shares of the backlog and of what somebody asks for, and what is left for a loop at rest. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { RecoveryHandlerOutcomeKind, RecoveryLoop } from "../dist/index.js";
import type { RecoveryCandidatePage, RecoveryLoopOptions } from "../dist/index.js";
import { loopOptions, QueueStore, terms } from "./support/lease-stores.ts";

test("one of four claims is for the backlog, from batch to batch, and an endless flow of it delays the others no further", async () => {
  for (const batchSize of [1, 3]) {
    const store = new QueueStore();
    const read: number[] = [];
    const known = [1, 2, 3, 4, 5];
    let newest = 100;
    const unread = [100];
    const loop = new RecoveryLoop(store, loopOptions({
      batchSize,
      listBacklog: async () => unread.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
      listCandidateKeys: async () => known.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
      handle: async ({ itemKey }) => {
        const id = itemKey[0]!;
        read.push(id);
        if (unread.includes(id)) unread.splice(unread.indexOf(id), 1);
        // More start than are read.
        for (let count = 0; count < 2 && newest < 160; count += 1) unread.push(newest += 1);
        return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
      },
    }));
    while (read.length < 40) await loop.runOnce();
    const kinds = read.slice(0, 40).map((id) => id >= 100);
    assert.deepEqual(kinds, kinds.map((_, index) => index % 4 === 0), String(batchSize));
    // The items of one batch wait again in the order in which they are supplied, so a round may begin with another of them.
    const others = read.slice(0, 40).filter((id) => id < 100);
    assert.ok(known.every((id) => Math.abs(others.filter((other) => other === id).length - 6) <= 1), "each of the others keeps its share of the rounds");
    const news = read.filter((id) => id >= 100);
    assert.deepEqual(news, news.toSorted((left, right) => left - right), "the one waiting longest first");
  }
});

test("an item of the backlog is claimed first however many wait, and one that is due as well comes like the others that are", async () => {
  const order = async (isDue: boolean) => {
    const read: number[] = [];
    const known = Array.from({ length: 50 }, (_, index) => index + 1);
    await new RecoveryLoop(new QueueStore(), loopOptions({
      batchSize: 100,
      listCandidateKeys: async () => (isDue ? [...known, 200] : known).map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
      listBacklog: async () => [Uint8Array.of(200)] as unknown as RecoveryCandidatePage,
      handle: async ({ itemKey }) => { read.push(itemKey[0]!); return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null }; },
    })).runOnce();
    assert.equal(read.length, 51, "each once");
    return read.indexOf(200);
  };
  assert.deepEqual([await order(false), await order(true)], [0, 50]);
});

test("an item of the backlog whose first attempt failed waits in the round like the others, and takes no turn from the next one", async () => {
  const read: number[] = [];
  const unread = [100];
  const loop = new RecoveryLoop(new QueueStore(), loopOptions({
    batchSize: 1,
    listBacklog: async () => unread.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    listCandidateKeys: async () => [1, 2, 3, 4, 5].map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    handle: async ({ itemKey }) => {
      const id = itemKey[0]!;
      read.push(id);
      if (id === 100) return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
      if (id === 101) unread.pop();
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  }));
  while (read.length < 7) await loop.runOnce();
  assert.deepEqual(read.splice(0), [100, 1, 2, 3, 4, 5, 100]);
  unread.push(101);
  while (read.length < 4) await loop.runOnce();
  assert.deepEqual(read, [101, 1, 2, 3]);
});

/** Runs a family of ten known items, of which `wished` names the ones asked for, until `count` attempts were made. */
async function readWithWishes(count: number, wished: () => readonly number[], overrides: Partial<RecoveryLoopOptions> = {}): Promise<number[]> {
  const read: number[] = [];
  const { handle } = loopOptions(overrides);
  const loop = new RecoveryLoop(new QueueStore(), loopOptions({
    listCandidateKeys: async () => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    listWished: async () => wished().map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    ...overrides,
    handle: async (each, context) => { read.push(each.itemKey[0]!); return await handle(each, context); },
  }));
  while (read.length < count) await loop.runOnce();
  return read.slice(0, count);
}

test("items asked for and the backlog have one of four claims each, and the round keeps half of them however many there are", async () => {
  for (const batchSize of [1, 3]) {
    let next = 100;
    // Each reading of either kind is followed by a new one of its kind.
    const [unread, asked] = [[100], [200]];
    const read = await readWithWishes(48, () => asked, {
      batchSize,
      listBacklog: async () => unread.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
      handle: async ({ itemKey: [id] }) => {
        if (id === unread[0]) unread[0] = next += 1;
        if (id === asked[0]) asked[0] = id! + 1;
        return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
      },
    });
    const kinds = read.map((id) => id >= 200 ? "asked for" : id >= 100 ? "backlog" : "round");
    assert.deepEqual(kinds, kinds.map((_, index) => (["backlog", "asked for", "round", "round"] as const)[index % 4]), String(batchSize));
  }
});

test("without anything asked for the claims are the ones of the round", async () => {
  const round = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
  assert.deepEqual(await readWithWishes(20, () => []), [...round, ...round]);
});

test("the items asked for are read before the round in the order of the asking, also one that is not on the family's page, and go to the end of the round", async () => {
  const asked = [77, 9];
  const read = await readWithWishes(20, () => asked, {
    handle: async ({ itemKey: [id] }) => {
      if (asked.includes(id!)) asked.splice(asked.indexOf(id!), 1);
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  });
  assert.deepEqual(read.slice(0, 11), [77, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10]);
  assert.equal(read.indexOf(9, 5) > 14, true, "the round does not read it at once again");
});

test("an item that is asked for and whose reading failed waits for its turn in the round, and the next one asked for takes the place", async () => {
  const asked = [10, 9];
  const read = await readWithWishes(14, () => asked, {
    batchSize: 1,
    handle: async ({ itemKey: [id] }) => {
      if (id === 10) return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
      if (id === 9) asked.pop();
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  });
  assert.deepEqual(read, [10, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 1, 2, 3]);
});

test("a look for the items asked for that fails is reported, keeps no claim of the round, and is made again only after a growing pause", async (context) => {
  context.mock.timers.enable({ apis: ["Date"], now: 0 });
  const failures: unknown[] = [];
  const looks: number[] = [];
  const failure = new Error("no answer");
  const loop = new RecoveryLoop(new QueueStore(), loopOptions({
    retryDelayMs: 1_000,
    listCandidateKeys: async () => [1, 2, 3].map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    listWished: async () => { looks.push(Date.now()); throw failure; },
    reportFailure: (error) => { failures.push(error); },
  }));
  for (let second = 0; second < 8; second += 1) {
    assert.deepEqual(await loop.runOnce(), { claimed: 3, completed: 3, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 });
    context.mock.timers.tick(1_000);
  }
  assert.deepEqual(looks, [0, 1_000, 3_000, 7_000]);
  assert.deepEqual(failures, [failure, failure, failure, failure]);
});

test("an item asked for whose reading is under way elsewhere holds up no other one asked for, and is read once that has ended", async () => {
  const store = new QueueStore();
  await store.enqueueCandidates({ family: "ordinary-test", candidateKeys: [Uint8Array.of(9)] });
  const elsewhere = await store.claimFirst({ ...terms, family: "ordinary-test", itemKeys: [Uint8Array.of(9)] });
  const asked = [9, 8];
  const read: number[] = [];
  const loop = new RecoveryLoop(store, loopOptions({
    batchSize: 1,
    listCandidateKeys: async () => [1, 2, 3, 4, 5, 6, 7].map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    listWished: async () => asked.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    handle: async ({ itemKey: [id] }) => {
      read.push(id!);
      if (asked.includes(id!)) asked.splice(asked.indexOf(id!), 1);
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  }));
  while (read.length < 3) await loop.runOnce();
  await store.complete(elsewhere!, async () => undefined);
  while (read.length < 5) await loop.runOnce();
  assert.deepEqual(read, [8, 1, 2, 3, 9]);
});

test("an item that is still asked for after its reading has its next turn after the others asked for, and never comes twice in a row", async () => {
  const known = Array.from({ length: 60 }, (_, index) => index + 1);
  const asked = [201, 3, 202, 203];
  const read = await readWithWishes(60, () => asked, {
    batchSize: 60,
    listCandidateKeys: async () => known.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    handle: async ({ itemKey: [id] }) => {
      // Both 201 and 3 have more to read than one reading takes.
      if (id === 202 || id === 203) asked.splice(asked.indexOf(id), 1);
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  });
  // The round comes to 3 itself just before the turn of the wishes, which then passes it over.
  assert.deepEqual(read.slice(0, 25), [201, 1, 2, 3, 202, 4, 5, 6, 3, 7, 8, 9, 203, 10, 11, 12, 201, 13, 14, 15, 3, 16, 17, 18, 201]);
  assert.deepEqual(read.filter((id, index) => id === read[index - 1]), [], "no two readings of one item in a row");
});

test("where nothing else is due a batch ends once each item asked for was read, so that a pause comes before the next reading", async () => {
  for (const listed of [[], [8, 9]]) {
    const batches: number[] = [];
    const read: number[] = [];
    const asked = async () => [8, 9].map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage;
    const loop = new RecoveryLoop(new QueueStore(), loopOptions({
      listWished: asked, listCandidateKeys: async () => listed.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
      handle: async ({ itemKey: [id] }) => { read.push(id!); return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null }; },
    }));
    for (let batch = 0; batch < 6; batch += 1) {
      await loop.runOnce();
      assert.deepEqual([...new Set(read)].sort(), [8, 9]);
      batches.push(read.splice(0).length);
    }
    // With readings of the round between them a turn of the wishes comes now and then, and it may be for one read before.
    assert.ok(batches.every((count) => count <= (listed.length === 0 ? 2 : 3)), String(batches));
  }
});

test("the items for a loop at rest are read after all that is due, one for each time that they are named, and end the batch", async () => {
  const read: number[] = [];
  const due = [1, 2];
  const named = [[8, 9], [9], []];
  let failed = false;
  const store = new QueueStore();
  const loop = new RecoveryLoop(store, loopOptions({
    batchSize: 10,
    listCandidateKeys: async () => due.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    listAtRest: async () => {
      if (failed) throw new Error("no answer");
      return (named.shift() ?? []).map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage;
    },
    handle: async ({ itemKey: [id] }) => {
      read.push(id!);
      if (due.includes(id!)) due.splice(due.indexOf(id!), 1);
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  }));
  assert.equal((await loop.runOnce()).claimed, 4);
  assert.deepEqual(read, [1, 2, 8, 9]);
  assert.equal((await loop.runOnce()).claimed, 0);
  failed = true;
  due.push(3);
  assert.equal((await loop.runOnce()).claimed, 1, "a look that fails costs no other item");
});

test("an item for a loop at rest whose attempt failed is taken again once its pause is over", async () => {
  let attempts = 0;
  const loop = new RecoveryLoop(new QueueStore(), loopOptions({
    batchSize: 1,
    listCandidateKeys: async () => [] as unknown as RecoveryCandidatePage,
    listAtRest: async () => [Uint8Array.of(8)] as unknown as RecoveryCandidatePage,
    handle: async () => {
      attempts += 1;
      return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
    },
  }));
  for (let batch = 0; batch < 2; batch += 1) await loop.runOnce();
  assert.equal(attempts, 2);
});

test("an item asked for is read out of its turn where nothing else is due", async () => {
  const asked = [8, 9];
  const read = await readWithWishes(2, () => asked, {
    listCandidateKeys: async () => [] as never,
    handle: async () => { asked.shift(); return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null }; },
  });
  assert.deepEqual(read, [8, 9]);
});
