import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { syncBuiltinESMExports } from "node:module";
import { setTimeout as wait } from "node:timers/promises";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { answerWithinAttempt, columnKey, LeaseMutationResult, PostgresqlRecoveryLeaseStore, RecoveryCandidatePager, RecoveryHandlerOutcomeKind, RecoveryItemGivenUpError, RecoveryItemLeftBehindError, RecoveryItemRefusedError, RecoveryLoop, RecoveryQueue, RecoveryRaceLostError } from "../dist/index.js";
import type { ClaimFirstInput, RecoveryCause, RecoveryLeaseStore, RecoveryLoopOptions, RecoveryLoopRun } from "../dist/index.js";
import { FakeLeaseStore, lease, loopOptions, QueueStore, terms } from "./support/lease-stores.ts";

test("validates every loop bound before candidate discovery", () => {
  let discoveryCalls = 0;
  const options = loopOptions({
    itemDeadlineMs: 100,
    leaseDurationMs: 100,
    listCandidateKeys: async () => {
      discoveryCalls += 1;
      return [] as never;
    },
  });
  assert.throws(
    () => new RecoveryLoop(new FakeLeaseStore([]), options),
    /itemDeadlineMs must be less than leaseDurationMs/u,
  );
  assert.equal(discoveryCalls, 0);
});

test("rejects duplicate keys and unsafe values before any PostgreSQL callback", async () => {
  let calls = 0;
  const mustNotAsk = async () => { calls += 1; throw new Error("must not ask"); };
  const store = new PostgresqlRecoveryLeaseStore({ transaction: mustNotAsk, query: mustNotAsk } as never);
  const key = Uint8Array.of(0, 255, 0);
  const twice = [key, Uint8Array.from(key)];
  await assert.rejects(store.enqueueCandidates({ family: "test", candidateKeys: twice }), /must not contain duplicates/u);
  await assert.rejects(store.claimFirst({ ...terms, family: "test", itemKeys: twice }), /must not contain duplicates/u);
  for (const [family, keys] of [["", [key]], ["bad\u0000family", [key]], ["bounds", [new Uint8Array()]], ["bounds", [new Uint8Array(4_097)]]] as const) {
    await assert.rejects(store.enqueueCandidates({ family, candidateKeys: keys }));
    await assert.rejects(store.claimFirst({ ...terms, family, itemKeys: keys }));
  }
  const base = { ...terms, family: "bounds", itemKeys: [key] };
  for (const input of [
    { ...base, itemKeys: [] },
    { ...base, itemKeys: Array.from({ length: 101 }, (_, index) => Uint8Array.of(index)) },
    { ...base, workerId: new Uint8Array() },
    { ...base, leaseDurationMs: 86_400_001 },
    { ...base, leaseToken: "no UUID" },
  ]) await assert.rejects(store.claimFirst(input));
  await assert.rejects(store.fail(lease(1), { failureCode: "bad\u0000code", failureEvidence: Uint8Array.of(1) }));
  await assert.rejects(store.fail(lease(1), { failureCode: "bad", failureEvidence: new Uint8Array(4_097) }));
  assert.deepEqual([calls, await store.enqueueCandidates({ family: "test", candidateKeys: [] })], [0, []], "without a candidate there is nothing to ask");
});

test("abandoned rows are deleted last, so that this transaction waits for no other Worker while it holds them", async () => {
  const statements: Array<Readonly<{ text: string; values?: readonly unknown[] }>> = [];
  const key = Uint8Array.of(1);
  const store = new PostgresqlRecoveryLeaseStore({
    transaction: async (run: (session: unknown) => Promise<unknown>) => await run({
      query: async (statement: Readonly<{ text: string; values?: readonly unknown[] }>) => {
        statements.push(statement);
        return { rows: statement.text.includes("recovery:waiting-candidates") ? [{ item_key: key, attempt_count: "2", due_in_ms: "30" }] : [], rowCount: 1 };
      },
    }),
  } as never);
  assert.deepEqual(await store.enqueueCandidates({ family: "ordinary-test", candidateKeys: [key] }), [{ itemKey: key, attempts: 2, dueInMs: 30 }]);
  assert.deepEqual(statements.map(({ text }) => /INSERT INTO|waiting-candidates|DELETE FROM/u.exec(text)?.[0]), ["INSERT INTO", "waiting-candidates", "DELETE FROM"]);
  assert.deepEqual(statements.at(-1)?.values, ["ordinary-test", [Buffer.from(key)]], "the supplied candidates keep their rows");
  statements.length = 0;
  await RecoveryQueue.openAsked(store, loopOptions(), [key]);
  assert.deepEqual(statements.map(({ text }) => /INSERT INTO|waiting-candidates|DELETE FROM/u.exec(text)?.[0]), ["INSERT INTO", "waiting-candidates"],
    "who names only the items asked for spares the rows of the batch under way");
});

test("a batch orders its items once and offers each claim a few of them, however many wait", async () => {
  for (const waiting of [100, 1_000]) {
    let ordered = 0;
    const offered: number[] = [];
    const queue = new QueueStore();
    const store: RecoveryLeaseStore = {
      enqueueCandidates: async (input) => { ordered += input.candidateKeys.length; return await queue.enqueueCandidates(input); },
      claimFirst: async (input) => { offered.push(input.itemKeys.length); return await queue.claimFirst(input); },
      complete: async (...settled) => await queue.complete(...settled), retry: async (settled) => await queue.retry(settled),
      applyWhileOwned: queue.applyWhileOwned, fail: queue.fail,
    };
    const keys = Array.from({ length: waiting }, (_, index) => Uint8Array.of(index >> 8, index & 255, 1));
    const run = await new RecoveryLoop(store, loopOptions({ batchSize: waiting, listCandidateKeys: async () => keys as never })).runOnce();
    assert.deepEqual([run.completed, ordered, offered.length], [waiting, waiting, waiting]);
    assert.ok(Math.max(...offered) <= 8, `${String(Math.max(...offered))} keys for one claim`);
  }
});

test("a batch goes on behind the items that another Worker took meanwhile, and leaves them to the next one", async () => {
  const store = new QueueStore();
  const keys = Array.from({ length: 30 }, (_, index) => Uint8Array.of(index));
  const queue = await RecoveryQueue.open(store, loopOptions(), { keys });
  const elsewhere = [0, 2, ...Array.from({ length: 20 }, (_, index) => index + 5)];
  for (const id of elsewhere) assert.ok(await store.claimFirst({ ...terms, family: "ordinary-test", itemKeys: [Uint8Array.of(id)] }));
  const taken: number[] = [];
  for (let claimed = await queue.claim(false); claimed !== null; claimed = await queue.claim(false)) taken.push(claimed.lease.itemKey[0]!);
  assert.deepEqual(taken, [1, 3, 4, 25, 26, 27, 28, 29]);
  assert.equal(await queue.claim(true), null);
});

test("an item that becomes due during a batch is taken behind the ones due before, and none is asked for too early", async () => {
  const offered: number[][] = [];
  const store = new QueueStore();
  const queue = await RecoveryQueue.open({
    ...store, enqueueCandidates: async () => [[1, 0], [2, 0], [3, 40], [4, 60_000]].map(([id, dueInMs]) => ({ itemKey: Uint8Array.of(id!), dueInMs: dueInMs!, attempts: 1 })),
    claimFirst: async ({ itemKeys }: ClaimFirstInput) => { offered.push(itemKeys.map(([id]) => id!)); return lease(itemKeys[0]![0]!); },
  } as unknown as RecoveryLeaseStore, loopOptions(), { keys: [] });
  await queue.claim(false);
  await queue.claim(false);
  assert.equal(await queue.claim(false), null);
  await wait(45);
  await queue.claim(false);
  assert.equal(await queue.claim(false), null);
  assert.deepEqual(offered, [[1, 2], [2], [3]]);
});

// The database rounds each time up by a clock that runs on, so of two rows due at once the first can be told a little later.
test("an item told as due later than one behind it keeps its turn, and the one behind it is taken once", async () => {
  const queue = await RecoveryQueue.open({
    ...new QueueStore(), enqueueCandidates: async () => [[1, 40], [2, 0], [3, 0]].map(([id, dueInMs]) => ({ itemKey: Uint8Array.of(id!), dueInMs: dueInMs!, attempts: 1 })),
    claimFirst: async ({ itemKeys }: ClaimFirstInput) => lease(itemKeys[0]![0]!),
  } as unknown as RecoveryLeaseStore, loopOptions(), { keys: [] });
  const next = async () => (await queue.claim(false))?.lease.itemKey[0];
  assert.deepEqual([await next(), await next(), await next()], [2, 3, undefined]);
  await wait(45);
  assert.deepEqual([await next(), await next()], [1, undefined]);
});

test("an item that ended one attempt after another waits before the next one, and the others go on", async () => {
  const left = (id: number, attempt: number) => ({ ...lease(id), attempt, leftBehind: true });
  const tried: number[] = [];
  const told: unknown[] = [];
  const options = loopOptions({
    batchSize: 10, retryDelayMs: 50, leaseDurationMs: 1_000, random: () => 0, listCandidateKeys: async () => [] as never, reportFailure: (error) => { told.push(error); },
    handle: async ({ itemKey }) => {
      tried.push(itemKey[0]!);
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  });
  const store = new FakeLeaseStore([left(1, 2), left(2, 3), left(3, 9), lease(4), { ...lease(5), attempt: 9 }]);
  const run = await new RecoveryLoop(store, options).runOnce();
  assert.deepEqual(tried, [1, 4, 5], "the first repeat comes at once, and so does the attempt after the pause");
  assert.deepEqual(store.retryDelaysMs, [1_000, 12_800], "at least as long as the lease that ran out");
  assert.deepEqual([run.completed, run.retried], [3, 2]);
  assert.ok(told.every((error) => error instanceof RecoveryItemLeftBehindError));
  assert.deepEqual((told as RecoveryItemLeftBehindError[]).map(({ itemKey, claims }) => [itemKey[0], claims]), [[2, 2], [3, 8]]);

  tried.length = 0;
  await new RecoveryLoop(new FakeLeaseStore([left(1, 9)]), { ...options, handlesLeftBehind: true }).runOnce();
  assert.deepEqual(tried, [1], "a family that counts these attempts itself is asked");
});

test("a pause ends before the moment by which its item is needed, and keeps its length where nobody can tell that moment", async () => {
  const told: unknown[] = [];
  const pauses = async (neededBy: () => Promise<number | null>, leftBehind: boolean): Promise<readonly number[]> => {
    const store = new FakeLeaseStore([{ ...lease(1), attempt: 9, leftBehind }]);
    await new RecoveryLoop(store, loopOptions({
      retryDelayMs: 50, leaseDurationMs: 1_000, itemDeadlineMs: 30, random: () => 0, listCandidateKeys: async () => [] as never, reportFailure: (error) => { told.push(error); }, neededBy,
      handle: async () => ({ kind: RecoveryHandlerOutcomeKind.Undecided, cause: null }),
    })).runOnce();
    return store.retryDelaysMs;
  };
  for (const leftBehind of [false, true]) {
    const [pauseMs] = await pauses(async () => Date.now() + 5_030, leftBehind);
    assert.ok(pauseMs! > 4_000 && pauseMs! <= 5_000, `one attempt's time before the moment: ${pauseMs}`);
    assert.deepEqual(await pauses(async () => Date.now() + 40, leftBehind), [50], "never shorter than the family's own delay");
    assert.deepEqual(await pauses(async () => Date.now() - 1, leftBehind), [12_800], "nothing hurries after the moment");
    assert.deepEqual(await pauses(async () => null, leftBehind), [12_800]);
    told.length = 0;
    const failure = new Error("the database is away");
    assert.deepEqual(await pauses(async () => { throw failure; }, leftBehind), [12_800]);
    assert.ok(told.includes(failure));
    assert.deepEqual(await pauses(async () => await new Promise<never>(() => undefined), leftBehind), [12_800], "a question without an answer holds nothing up");
  }
});

test("items lost in one hang come back at different moments, each after five minutes at the latest and before the date it is needed for", async () => {
  const pauses = async (attempt: number, parts: readonly number[], overrides: Parameters<typeof loopOptions>[0] = {}): Promise<readonly number[]> => {
    const store = new FakeLeaseStore(parts.map((_part, index) => ({ ...lease(index + 1), attempt, leftBehind: true })));
    const left = [...parts];
    await new RecoveryLoop(store, loopOptions({
      retryDelayMs: 1_000, leaseDurationMs: 30_000, itemDeadlineMs: 20, random: () => left.shift()!, listCandidateKeys: async () => [] as never, reportFailure: () => undefined, ...overrides,
    })).runOnce();
    return store.retryDelaysMs;
  };
  assert.deepEqual(await pauses(3, [0, 0.5]), [30_000, 45_000]);
  assert.deepEqual(await pauses(8, [0, 0.5]), [128_000, 143_000]);
  assert.deepEqual(await pauses(20, [0, 0.5]), [270_000, 285_000], "also where the pause grows no more");
  assert.deepEqual(await pauses(3, [0, 0.5], { leaseDurationMs: 600_000 }), [150_000, 225_000], "a lease longer than the longest pause makes none longer");
  const date = Date.now() + 40_020;
  const byDate = { neededBy: async () => date };
  const [first, second] = await pauses(8, [0, 0.5], byDate);
  assert.ok(first! > 38_000 && first! <= 40_000, `the date comes first: ${first}`);
  // Half of what the lease is longer than an attempt, so that the lease of an attempt that ends its worker as well lasts beyond the date.
  assert.ok(second! > 23_000 && second! <= 25_010, `and the other item with the same date earlier: ${second}`);
  const soon = { neededBy: async () => Date.now() + 5_000 };
  assert.deepEqual(await pauses(8, [0.5], soon), [1_000], "never shorter than the family's own delay");
});

test("the question for an item's date ends with the lease, so that no other worker has the item while its pause is written", async () => {
  const beganMs = Date.now();
  await new RecoveryLoop(new FakeLeaseStore([{ ...lease(1), attempt: 9 }]), loopOptions({
    leaseDurationMs: 600, itemDeadlineMs: 590, listCandidateKeys: async () => [] as never, neededBy: async () => await new Promise<never>(() => undefined),
    handle: async () => { await wait(450); return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null }; },
  })).runOnce();
  assert.ok(Date.now() - beganMs < 950, "the question took its full time again");
});

test("bounds independent work concurrency", async () => {
  const leases = [lease(1), lease(2), lease(3)];
  const store = new FakeLeaseStore(leases);
  let activeHandlers = 0;
  let maximumActiveHandlers = 0;
  const loop = new RecoveryLoop(
    store,
    loopOptions({
      concurrency: 2,
      handle: async (claimed) => {
        activeHandlers += 1;
        maximumActiveHandlers = Math.max(maximumActiveHandlers, activeHandlers);
        await wait(5);
        activeHandlers -= 1;
        switch (claimed.itemKey[0]) {
          case 1:
            return {
              kind: RecoveryHandlerOutcomeKind.Complete,
              cause: null,
              apply: async () => undefined,
            };
          case 2:
            return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
          case 3:
            return {
              kind: RecoveryHandlerOutcomeKind.Fail,
              cause: null,
              failureCode: "poisoned",
              failureEvidence: Uint8Array.of(0, 255),
            };
          default:
            throw new Error("unexpected lease");
        }
      },
    }),
  );

  assert.deepEqual(await loop.runOnce(), {
    claimed: 3,
    completed: 1,
    retried: 1,
    permanentlyFailed: 1,
    leaseLost: 0,
    errors: 0,
  });
  assert.equal(maximumActiveHandlers, 2);
  assert.equal(store.maximumOutcomeTransactions, 1);
});

test("every attempt ends within its own lease, however long the items before it took, and no item is leased before its turn", async (context) => {
  context.mock.timers.enable({ apis: ["Date", "setTimeout"], now: 0 });
  const ends = new Map<number, number>();
  const leased: number[] = [];
  let next = 0;
  const keys = Array.from({ length: 12 }, (_, index) => Uint8Array.of(index + 1));
  const store = new FakeLeaseStore(keys.map(([id]) => lease(id!)));
  store.claimFirst = async ({ itemKeys: [first], leaseDurationMs }) => {
    // Asking takes time as well, and the lease begins only when the server has it.
    context.mock.timers.tick(40);
    const id = first![0]!;
    ends.set(id, Date.now() + leaseDurationMs);
    leased.push(id);
    return { ...lease(id), leaseExpiresAtEpochMs: Date.now() + leaseDurationMs };
  };
  const loop = new RecoveryLoop(store, loopOptions({
    batchSize: 10, itemDeadlineMs: 100, leaseDurationMs: 300,
    listCandidateKeys: async () => keys as never,
    handle: async ({ itemKey }, { deadlineEpochMs }) => {
      next += 1;
      assert.deepEqual(leased, keys.slice(0, next).map(([id]) => id), "the items behind it wait without a lease");
      assert.equal(deadlineEpochMs - Date.now(), 100, "a whole attempt");
      assert.ok(deadlineEpochMs < ends.get(itemKey[0]!)!, `item ${String(itemKey[0])}`);
      context.mock.timers.tick(90);
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  }));
  assert.deepEqual(await loop.runOnce(), { claimed: 10, completed: 10, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 });
});

test("an attempt whose lease took long to come has what is left of it, and one whose lease is over is not begun", async (context) => {
  context.mock.timers.enable({ apis: ["Date", "setTimeout"], now: 0 });
  const store = new FakeLeaseStore([lease(1), lease(2)]);
  const claim = store.claimFirst.bind(store);
  const claimsTake = [250, 300];
  store.claimFirst = async (input) => {
    context.mock.timers.tick(claimsTake.shift()!);
    return await claim(input);
  };
  const left: number[] = [];
  const loop = new RecoveryLoop(store, loopOptions({
    itemDeadlineMs: 100, leaseDurationMs: 300,
    handle: async (_claimed, { deadlineEpochMs }) => {
      left.push(deadlineEpochMs - Date.now());
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  }));
  assert.deepEqual(await loop.runOnce(), { claimed: 2, completed: 1, retried: 0, permanentlyFailed: 0, leaseLost: 1, errors: 0 });
  assert.deepEqual(left, [50]);
  assert.equal(store.retryDelaysMs.length, 0, "whoever has the item now keeps it");
});

test("an item is taken once in a batch, though it is due again at once", async () => {
  const keys = [Uint8Array.of(1), Uint8Array.of(2)];
  const store = new QueueStore();
  const handled: number[] = [];
  const loop = new RecoveryLoop(store, loopOptions({
    retryDelayMs: 0, listCandidateKeys: async () => keys as never,
    handle: async ({ itemKey }) => {
      handled.push(itemKey[0]!);
      return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
    },
  }));
  assert.equal((await loop.runOnce()).retried, 2);
  assert.deepEqual(handled, [1, 2]);
});

test("a claim that fails ends the batch once the attempts under way are settled", async () => {
  const lost = new Error("connection lost");
  const store = new FakeLeaseStore([lease(1), lease(2), lease(3)]);
  let claims = 0;
  let settled = 0;
  store.claimFirst = async () => {
    claims += 1;
    if (claims === 2) throw lost;
    return lease(claims);
  };
  await assert.rejects(new RecoveryLoop(store, loopOptions({
    concurrency: 2,
    handle: async () => {
      await wait(5);
      settled += 1;
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  })).runOnce(), lost);
  assert.deepEqual([claims, settled], [2, 1]);
});

/** Stops the clock and every timer, the loop's pauses included, until the test moves them on. */
function stoppedClock(context: TestContext): void {
  context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
  // The loop imports the timer by its name, which follows the mocked one only so.
  syncBuiltinESMExports();
  context.after(() => {
    context.mock.timers.reset();
    syncBuiltinESMExports();
  });
}

/** Moves the stopped clock on in steps of `stepMs` until `running` ends; each step comes only once the loop has nothing left to do. */
async function movedOnUntilOver(context: TestContext, running: Promise<void>, stepMs: number): Promise<void> {
  let over = false;
  const ended = running.finally(() => { over = true; });
  for (let turn = 0; !over && turn < 10_000; turn += 1) {
    await new Promise((resolve) => { setImmediate(resolve); });
    if (!over) context.mock.timers.tick(stepMs);
  }
  assert.ok(over, "the loop never ended");
  await ended;
}

test("a list or a claim that fails stays in its family, which tries again ever later, and only a store that is none ends it", async (context) => {
  stoppedClock(context);
  const slow = Object.assign(new Error("canceling statement due to statement timeout"), { code: "57014" });
  const gone = new Error("connect ECONNREFUSED");
  for (const failing of ["listBacklog", "listCandidateKeys", "enqueueCandidates", "claimFirst"] as const) {
    const controller = new AbortController();
    const store = new FakeLeaseStore([lease(1), lease(2)]);
    const reported: unknown[] = [];
    const runs: unknown[] = [];
    const askedAt: number[] = [];
    let storeIsGone = false;
    const [claim, enqueue] = [store.claimFirst.bind(store), store.enqueueCandidates.bind(store)];
    const times = 4;
    const fails = async () => {
      askedAt.push(Date.now());
      if (askedAt.length !== times) throw slow;
    };
    store.claimFirst = async (input) => {
      if (failing === "claimFirst") await fails();
      return await claim(input);
    };
    store.enqueueCandidates = async () => {
      if (failing === "enqueueCandidates") await fails();
      return await enqueue();
    };
    await movedOnUntilOver(context, new RecoveryLoop(store, loopOptions({
      batchSize: 1, pollingDelayMs: 1, retryDelayMs: 20,
      listBacklog: async () => { if (failing === "listBacklog") await fails(); return [] as never; },
      listCandidateKeys: async () => { if (failing === "listCandidateKeys") await fails(); return [Uint8Array.of(1)] as never; },
      confirmStore: async () => { if (storeIsGone) throw gone; },
      reportFailure: (error) => { reported.push(error); },
    })).runUntilAborted(controller.signal, ({ completed, errors }, storeFailure, familyFailure) => {
      runs.push([completed, errors, storeFailure?.error ?? null, familyFailure?.error ?? null]);
      if (completed === 1) storeIsGone = true;
      if (errors > 0) controller.abort();
    }), 1);
    assert.deepEqual(runs, [[0, 0, null, slow], [0, 0, null, slow], [0, 0, null, slow], [1, 0, null, null], [0, 1, gone, slow]], failing);
    assert.deepEqual(reported, [slow, slow, slow, slow, gone], failing);
    const pauses = askedAt.slice(1).map((at, index) => at - askedAt[index]!);
    [19, 39, 79].forEach((least, index) => assert.ok(pauses[index]! >= least, `${failing}: pause ${String(index)} of ${String(pauses[index])} ms`));
    assert.ok(pauses[3]! < 79, `${failing}: a list that came right is asked for as before`);
  }
});

test("a family's pause stays far below the age at which its items count as too old, however long its list fails", async (context) => {
  stoppedClock(context);
  const controller = new AbortController();
  const askedAt: number[] = [];
  const running = new RecoveryLoop(new FakeLeaseStore([]), loopOptions({
    pollingDelayMs: 250, retryDelayMs: 1_000,
    listCandidateKeys: async () => { askedAt.push(Date.now()); throw new Error("canceling statement due to statement timeout"); },
  })).runUntilAborted(controller.signal, () => undefined);
  for (let turn = 0; askedAt.length < 8 && turn < 1_000; turn += 1) {
    await new Promise((resolve) => { setImmediate(resolve); });
    context.mock.timers.tick(100);
  }
  controller.abort();
  await running;
  const pauses = askedAt.slice(1).map((at, index) => Math.round((at - askedAt[index]!) / 1_000));
  assert.deepEqual(pauses, [1, 2, 4, 5, 5, 5, 5]);
});

test("a family that settled items before a claim failed rests as after a first failure", async (context) => {
  stoppedClock(context);
  const controller = new AbortController();
  const settledAt: number[] = [];
  let claims = 0;
  const store = new FakeLeaseStore([lease(1), lease(2), lease(3), lease(4), lease(5), lease(6)]);
  const claim = store.claimFirst.bind(store);
  store.claimFirst = async (input) => {
    claims += 1;
    if (claims % 2 === 0) throw new Error("canceling statement due to statement timeout");
    return await claim(input);
  };
  await movedOnUntilOver(context, new RecoveryLoop(store, loopOptions({
    batchSize: 2, concurrency: 1, pollingDelayMs: 1, retryDelayMs: 20,
    handle: async () => { settledAt.push(Date.now()); return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null }; },
  })).runUntilAborted(controller.signal, () => { if (settledAt.length === 5) controller.abort(); }), 1);
  const last = settledAt[4]! - settledAt[3]!;
  assert.ok(last < 160, `the fourth pause of ${String(last)} ms did not grow to 160`);
});

test("an undecided item keeps its lease's count and waits longer after every attempt", async () => {
  const attempts = [1, 2, 3, 40];
  const store = new FakeLeaseStore(attempts.map((attempt) => ({ ...lease(attempt), attempt })));
  const written: number[] = [];
  const loop = new RecoveryLoop(store, loopOptions({
    retryDelayMs: 1_000,
    handle: async ({ attempt }) => ({
      kind: RecoveryHandlerOutcomeKind.Undecided,
      cause: null,
      ...(attempt === 2 ? {} : { apply: async () => { written.push(attempt); } }),
    }),
  }));
  assert.deepEqual(await loop.runOnce(), {
    claimed: 4, completed: 0, retried: 4, permanentlyFailed: 0, leaseLost: 0, errors: 0,
  });
  assert.deepEqual(store.retryDelaysMs, [1_000, 2_000, 4_000, 300_000]);
  assert.deepEqual(written, [1, 3, 40]);
});

test("the wait of an undecided item never falls below the family's own delay", async () => {
  for (const [retryDelayMs, expected] of [[3_600_000, 3_600_000], [0, 0]] as const) {
    const store = new FakeLeaseStore([{ ...lease(1), attempt: Number.MAX_SAFE_INTEGER }]);
    await new RecoveryLoop(store, loopOptions({
      retryDelayMs, handle: async () => ({ kind: RecoveryHandlerOutcomeKind.Undecided, cause: null }),
    })).runOnce();
    assert.deepEqual(store.retryDelaysMs, [expected]);
  }
});

test("an item whose attempts throw or run out of time waits longer after each, and one lost to another transaction does not", async () => {
  const failing: ReadonlyArray<readonly [string, RecoveryLoopOptions["handle"], number]> = [
    ["thrown", async () => { throw new Error("infrastructure"); }, 4_000],
    ["out of time", async () => await new Promise<never>(() => undefined), 4_000],
    ["lost race", async () => { throw new RecoveryRaceLostError("another writer came first"); }, 1_000],
    ["lock wait", async () => { throw Object.assign(new Error("lock timeout"), { code: "55P03" }); }, 1_000],
  ];
  for (const [name, handle, expected] of failing) {
    const store = new FakeLeaseStore([{ ...lease(1), attempt: 3 }]);
    assert.equal((await new RecoveryLoop(store, loopOptions({ retryDelayMs: 1_000, itemDeadlineMs: 10, handle })).runOnce()).retried, 1);
    assert.deepEqual(store.retryDelaysMs, [expected], name);
  }
});

test("a family can keep the pauses of its items short, whatever kept them from being settled", async () => {
  const undecided = { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null } as const;
  const failing: ReadonlyArray<readonly [string, RecoveryLoopOptions["handle"]]> = [
    ["undecided", async () => undecided],
    ["thrown", async () => { throw new Error("infrastructure"); }],
    ["not written", async () => ({ ...undecided, apply: async () => { throw new Error("refused"); } })],
  ];
  for (const [name, handle] of failing) {
    for (const [longestItemPauseMs, expected] of [[5_000, 5_000], [undefined, 300_000]] as const) {
      const store = new FakeLeaseStore([{ ...lease(1), attempt: 40 }]);
      await new RecoveryLoop(store, loopOptions({ retryDelayMs: 1_000, handle, ...(longestItemPauseMs === undefined ? {} : { longestItemPauseMs }) })).runOnce();
      assert.equal(store.retryDelaysMs.at(-1), expected, name);
    }
  }
  assert.throws(() => new RecoveryLoop(new FakeLeaseStore([]), loopOptions({ longestItemPauseMs: -1 })), /longestItemPauseMs/u);
});

test("an answer is awaited for a share of the attempt, which leaves time to write down its absence", async (context) => {
  context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
  const attempt = { deadlineEpochMs: 1_000 };
  let failure: unknown;
  const silent = answerWithinAttempt(() => new Promise(() => undefined), attempt).catch((error: unknown) => { failure = error; });
  context.mock.timers.tick(749);
  await Promise.resolve();
  assert.equal(failure, undefined);
  context.mock.timers.tick(1);
  await silent;
  assert.match(String(failure), /did not answer/u);
  assert.equal(await answerWithinAttempt(async () => "answer", attempt), "answer");
  await assert.rejects(answerWithinAttempt(async () => { throw new Error("refused"); }, attempt), /refused/u);
});

test("an engine is told until when its answer is awaited, and is not asked once the attempt is over", async (context) => {
  context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
  assert.equal(await answerWithinAttempt(async (waitsUntilEpochMs) => waitsUntilEpochMs, { deadlineEpochMs: 1_000 }), 750);
  context.mock.timers.setTime(1_000);
  await assert.rejects(answerWithinAttempt(async () => assert.fail("asked too late"), { deadlineEpochMs: 1_000 }), /no time left/u);
});

test("binds guarded intermediate applies to the current lease without spanning external work", async () => {
  const store = new FakeLeaseStore([lease(1)]);
  const events: string[] = [];
  const loop = new RecoveryLoop(
    store,
    loopOptions({
      handle: async (_claimed, context) => {
        assert.equal(store.outcomeTransactions, 0);
        events.push("handler");
        assert.equal(
          await context.applyWhileOwned(async () => {
            events.push("intermediate-apply");
          }),
          LeaseMutationResult.Applied,
        );
        assert.equal(store.outcomeTransactions, 0);
        events.push("external-work");
        return {
          kind: RecoveryHandlerOutcomeKind.Complete,
          cause: null,
          apply: async () => {
            events.push("final-apply");
          },
        };
      },
    }),
  );

  assert.deepEqual(await loop.runOnce(), {
    claimed: 1,
    completed: 1,
    retried: 0,
    permanentlyFailed: 0,
    leaseLost: 0,
    errors: 0,
  });
  assert.deepEqual(events, [
    "handler",
    "intermediate-apply",
    "external-work",
    "final-apply",
  ]);
  assert.deepEqual(store.intermediateLeaseTokens, [lease(1).leaseToken]);
});

test("an item whose key cannot be recovered fails for good unseen by the handler, and its sibling is served", async () => {
  const [key] = await new RecoveryCandidatePager().page(
    { query: async () => ({ rowCount: 1, rows: [{ id: new Uint8Array(4_097), wrapped: false }] }) } as never,
    { family: "test", text: "", key: columnKey("id") }, 1);
  assert(key !== undefined);
  const store = new FakeLeaseStore([{ ...lease(1), itemKey: key }, lease(2)]);
  const handled: Uint8Array[] = [];
  const loop = new RecoveryLoop(store, loopOptions({
    handle: async ({ itemKey }) => {
      handled.push(itemKey);
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  }));
  assert.deepEqual(await loop.runOnce(), { claimed: 2, completed: 1, retried: 0, permanentlyFailed: 1, leaseLost: 0, errors: 0 });
  assert.deepEqual(handled, [lease(2).itemKey]);
  assert.deepEqual(store.failures.map(({ failureCode }) => failureCode), ["unrecoverableKey"]);
  const digest = createHash("sha256").update(new Uint8Array(4_097)).digest("hex");
  assert.match(new TextDecoder().decode(store.failures[0]?.failureEvidence), new RegExp(digest, "u"));
});

test("an attempt that still writes when its time is over leaves its lease to run out, and nothing waits for that write", async () => {
  const store = new FakeLeaseStore([lease(1), lease(2)]);
  let endWrite = () => {};
  const slowWrite = new Promise<void>((resolve) => { endWrite = resolve; });
  // The attempt's own transaction holds the lease's row, so PostgreSQL would answer a retry like this.
  const retry = store.retry.bind(store);
  store.retry = async (...input) => {
    if (store.outcomeTransactions > 0) throw new Error("canceling statement due to lock timeout");
    return await retry(...input);
  };
  const failures: string[] = [];
  const loop = new RecoveryLoop(store, loopOptions({
    itemDeadlineMs: 10,
    handle: async ({ itemKey }, context) => {
      if (itemKey[0] === 1) await context.applyWhileOwned(async () => await slowWrite);
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
    reportFailure: (error) => { failures.push(String(error)); },
  }));
  assert.deepEqual(await loop.runOnce(), { claimed: 2, completed: 1, retried: 1, permanentlyFailed: 0, leaseLost: 0, errors: 0 });
  assert.deepEqual(failures, ["Error: recovery handler deadline exceeded"]);
  assert.deepEqual(store.retryDelaysMs, []);
  endWrite();
});

test("an attempt whose time is over begins no write any more", async () => {
  const store = new FakeLeaseStore([lease(1)]);
  let late: Promise<LeaseMutationResult> | undefined;
  await new RecoveryLoop(store, loopOptions({
    itemDeadlineMs: 10,
    handle: async (_lease, context) => {
      await new Promise((resolve) => { context.signal.addEventListener("abort", resolve, { once: true }); });
      late = context.applyWhileOwned(async () => assert.fail("written after the attempt"));
      await late;
      return await new Promise<never>(() => undefined);
    },
  })).runOnce();
  assert.equal(await late, LeaseMutationResult.LeaseLost);
  assert.deepEqual(store.intermediateLeaseTokens, []);
  assert.deepEqual(store.retryDelaysMs, [50]);
});

test("a timed-out handler retries while unrelated work completes", async () => {
  const store = new FakeLeaseStore([lease(1), lease(2)]);
  const never = new Promise<never>(() => undefined);
  const loop = new RecoveryLoop(
    store,
    loopOptions({
      concurrency: 2,
      itemDeadlineMs: 10,
      leaseDurationMs: 100,
      handle: async (claimed, context) => {
        if (claimed.itemKey[0] === 1) {
          context.signal.addEventListener("abort", () => undefined, { once: true });
          return await never;
        }
        return {
          kind: RecoveryHandlerOutcomeKind.Complete,
          cause: null,
          apply: async () => undefined,
        };
      },
    }),
  );

  const result = await loop.runOnce();
  assert.equal(result.completed, 1);
  assert.equal(result.retried, 1);
  assert.equal(result.errors, 0);
});

test("a caught error is reported once, whatever becomes of its item, and a caught nothing is not", async () => {
  const thrown = new TypeError("stored text");
  const answered = new Error("host unreachable");
  const reported: unknown[] = [];
  const store = new FakeLeaseStore([lease(1), lease(2), lease(3), lease(4), lease(5)]);
  const loop = new RecoveryLoop(store, loopOptions({
    reportFailure: (error) => { reported.push(error); },
    handle: async ({ itemKey }) => {
      const cause = { error: answered };
      switch (itemKey[0]) {
        case 1: throw thrown;
        case 2: return { kind: RecoveryHandlerOutcomeKind.Undecided, cause };
        case 3: return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause };
        case 4: return { kind: RecoveryHandlerOutcomeKind.Fail, failureCode: "poisoned", failureEvidence: Uint8Array.of(1), cause };
        default: return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
      }
    },
  }));
  assert.deepEqual(await loop.runOnce(), { claimed: 5, completed: 1, retried: 3, permanentlyFailed: 1, leaseLost: 0, errors: 0 });
  const givenUp = reported.pop();
  assert.deepEqual(reported.map((error) => error === thrown ? "thrown" : error === answered ? "answered" : error), ["thrown", "answered", "answered"]);
  assert.ok(givenUp instanceof RecoveryItemGivenUpError && givenUp.cause === answered, "the item that failed for good names itself, with the error as its cause");
});

test("an item that is given up for good is reported once with its reason, though no error was behind it, and only when that is stored", async () => {
  const reported: unknown[] = [];
  const unrecoverable = { ...lease(1), itemKey: Uint8Array.of(0xff, 1) };
  const store = new FakeLeaseStore([unrecoverable, lease(2), lease(3), lease(4)]);
  const options = loopOptions({
    reportFailure: (error) => {
      if (error instanceof RecoveryItemGivenUpError) assert.equal("cause" in error, false);
      reported.push(error instanceof RecoveryItemGivenUpError ? [[...error.itemKey], error.reason] : error);
    },
    handle: async ({ itemKey }) => {
      switch (itemKey[0]) {
        case 2: return { kind: RecoveryHandlerOutcomeKind.Fail, failureCode: "gap", failureEvidence: Uint8Array.of(1), cause: null };
        case 3: return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => ({ reason: "refused" }), cause: null };
        default: return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
      }
    },
  });
  const run = await new RecoveryLoop(store, options).runOnce();
  assert.deepEqual([run.permanentlyFailed, run.completed], [2, 2]);
  assert.deepEqual(reported.splice(0), [[[0xff, 1], "unrecoverableKey"], [[2], "gap"], [[3], "refused"]]);

  const lost = new FakeLeaseStore([lease(2), lease(3), lease(5)]);
  lost.fail = async () => LeaseMutationResult.LeaseLost;
  lost.complete = async (_lease, apply) => { await apply({ query: async () => ({ rows: [], rowCount: 0 }) }); return LeaseMutationResult.LeaseLost; };
  const caught = new Error("damaged");
  await new RecoveryLoop(lost, { ...options, handle: async (claimed, context) => claimed.itemKey[0] === 5
    ? { kind: RecoveryHandlerOutcomeKind.Fail, failureCode: "damage", failureEvidence: Uint8Array.of(1), cause: { error: caught } }
    : await options.handle(claimed, context) }).runOnce();
  assert.deepEqual(reported.splice(0), [caught], "another Worker has the items");

  const refused = Object.assign(new Error("lock timeout"), { code: "55P03" });
  const waiting = new FakeLeaseStore([lease(3)]);
  waiting.complete = async (_lease, apply) => { await apply({ query: async () => ({ rows: [], rowCount: 0 }) }); throw refused; };
  await new RecoveryLoop(waiting, options).runOnce();
  assert.deepEqual(reported.splice(0), [refused], "the write was rolled back");
});

test("an item whose write says that its data can never be stored is given up through the lease, reported once, and its sibling's work stands", async () => {
  const behind = Object.assign(new Error("duplicate key"), { code: "23505" });
  const refusal = new RecoveryItemRefusedError("changedOverlap", Uint8Array.of(7), behind);
  const reported: unknown[] = [];
  let confirmed = 0;
  const options = loopOptions({
    reportFailure: (error) => { reported.push(error); },
    confirmStore: async () => { confirmed += 1; },
    handle: async ({ itemKey }) => ({
      kind: itemKey[0] === 2 ? RecoveryHandlerOutcomeKind.Undecided : RecoveryHandlerOutcomeKind.Complete,
      apply: async () => { if (itemKey[0] !== 3) throw refusal; }, cause: null,
    }),
  });
  const store = new FakeLeaseStore([lease(1), lease(2), lease(3)]);
  const run = await new RecoveryLoop(store, options).runOnce();
  assert.deepEqual([run.permanentlyFailed, run.retried, run.completed, run.errors, confirmed], [2, 0, 1, 0, 0]);
  assert.deepEqual(store.failures, [{ failureCode: "changedOverlap", failureEvidence: Uint8Array.of(7) }, { failureCode: "changedOverlap", failureEvidence: Uint8Array.of(7) }]);
  assert.deepEqual(reported.splice(0).map((error) => error instanceof RecoveryItemGivenUpError && [[...error.itemKey], error.reason, error.cause]),
    [[[1], "changedOverlap", refusal], [[2], "changedOverlap", refusal]]);

  const lost = new FakeLeaseStore([lease(1)]);
  lost.fail = async () => LeaseMutationResult.LeaseLost;
  assert.deepEqual([(await new RecoveryLoop(lost, options).runOnce()).leaseLost, reported.splice(0)], [1, [refusal]], "another Worker has the item");

  const plain = new FakeLeaseStore([lease(1)]);
  const again = await new RecoveryLoop(plain, { ...options, handle: async () => ({ kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => { throw behind; }, cause: null }) }).runOnce();
  assert.deepEqual([again.permanentlyFailed, again.retried, reported.splice(0)], [0, 1, [behind]], "the same error of the database without that word");
});

test("a reporter that throws changes nothing that becomes of an item", async () => {
  const run = async (reportFailure: () => void) => {
    const store = new FakeLeaseStore([lease(1), lease(2), lease(3)]);
    const result = await new RecoveryLoop(store, loopOptions({
      reportFailure,
      handle: async ({ itemKey }) => {
        const cause = { error: new Error("caught") };
        if (itemKey[0] === 1) throw cause.error;
        return itemKey[0] === 2
          ? { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause }
          : { kind: RecoveryHandlerOutcomeKind.Undecided, cause };
      },
    })).runOnce();
    return { result, delays: store.retryDelaysMs };
  };
  let told = 0;
  const failing = await run(() => { told += 1; throw new Error("no sink"); });
  assert.equal(told, 3);
  assert.deepEqual(failing, await run(() => undefined));
});

test("a write that fails belongs to its item, and the first failure of the store itself reaches the observer beside its result", async () => {
  const controller = new AbortController();
  const [first, second] = [new Error("connection lost"), new Error("connection refused")];
  const refusedItem = new Error("the item's row is refused");
  let confirmed = 0;
  const reported: unknown[] = [];
  const observed: Array<Readonly<{ run: RecoveryLoopRun; storeFailure: RecoveryCause }>> = [];
  const store = new FakeLeaseStore([lease(1), lease(2), lease(3)]);
  const loop = new RecoveryLoop(store, loopOptions({
    reportFailure: (error) => { reported.push(error); },
    confirmStore: async () => { if ((confirmed += 1) > 1) throw confirmed === 2 ? first : second; },
    handle: async () => ({ kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => { throw refusedItem; }, cause: null }),
  }));
  await loop.runUntilAborted(controller.signal, (run, storeFailure) => {
    observed.push({ run, storeFailure });
    controller.abort();
  });
  assert.deepEqual(observed.map(({ run }) => run), [{ claimed: 3, completed: 0, retried: 1, permanentlyFailed: 0, leaseLost: 0, errors: 2 }]);
  assert.equal(observed[0]?.storeFailure?.error, first);
  assert.deepEqual(reported, [refusedItem, refusedItem, first, refusedItem, second]);
});

test("an item whose write failed is given back while the store is one to work with, and a store that is not ends the loop's Worker", async () => {
  const refused = (code: string) => Object.assign(new Error(`refused with ${code}`), { code });
  const another = new Error("another schema");
  const attempt = async (kind: "complete" | "undecided" | "fail", errors: readonly Error[], confirmStore = async () => undefined) => {
    const reported: unknown[] = [];
    const store = new FakeLeaseStore([{ ...lease(1), attempt: 3 }]);
    store.outcomeErrors.push(...errors);
    const apply = async () => undefined;
    const run = await new RecoveryLoop(store, loopOptions({
      retryDelayMs: 7,
      confirmStore,
      reportFailure: (error) => { reported.push(error); },
      handle: async () => {
        switch (kind) {
          case "complete": return { kind: RecoveryHandlerOutcomeKind.Complete, cause: null, apply };
          case "undecided": return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null, apply };
          case "fail": return { kind: RecoveryHandlerOutcomeKind.Fail, cause: null, failureCode: "poisoned", failureEvidence: Uint8Array.of(1) };
        }
      },
    })).runOnce();
    assert.equal(run.claimed, 1);
    return { counts: [run.completed, run.permanentlyFailed, run.retried, run.errors, store.outcomeWrites], delayMs: store.retryDelaysMs.at(-1), reported };
  };
  const cut = new Error("Connection terminated unexpectedly");
  const raceLost = new RecoveryRaceLostError("another writer came first");
  for (const error of [raceLost, refused("55P03"), refused("40P01"), refused("25P03"), refused("57014"), refused("23505"), cut]) {
    for (const kind of ["complete", "undecided", "fail"] as const) {
      const { counts, reported } = await attempt(kind, [error]);
      assert.deepEqual([counts, reported], [[0, 0, 1, 0, 2], [error]], `${kind}: ${error.message}`);
    }
    const again = refused("57P01");
    assert.deepEqual(await attempt("complete", [error, again]), { counts: [0, 0, 1, 0, 2], delayMs: error === raceLost || ("code" in error && ["55P03", "40P01"].includes(String(error.code))) ? 7 : 28, reported: [error, again] });
    assert.deepEqual((await attempt("complete", [error, refused("55P03")])).counts, [0, 0, 1, 0, 2], "the lease is left to run out");
  }
  const { counts, reported } = await attempt("complete", [cut], async () => { throw another; });
  assert.deepEqual([counts, reported], [[0, 0, 0, 1, 1], [cut, another]], "the item is not written again");
  for (const lost of [refused("55P03"), raceLost]) {
    assert.deepEqual((await attempt("complete", [lost], async () => { throw another; })).counts, [0, 0, 1, 0, 2], "it says nothing of the store");
  }
});

test("what an item has to say where PostgreSQL refuses its values is written with its return, and after no other failure", async () => {
  for (const [error, expected] of [
    [Object.assign(new Error("check"), { code: "23514" }), ["refusedValues"]], [Object.assign(new Error("text"), { code: "22021" }), ["refusedValues"]],
    [Object.assign(new Error("lock"), { code: "55P03" }), []], [Object.assign(new Error("shutdown"), { code: "57P01" }), []], [new Error("Connection terminated unexpectedly"), []],
  ] as const) {
    for (const kind of [RecoveryHandlerOutcomeKind.Complete, RecoveryHandlerOutcomeKind.Undecided] as const) {
      const store = new FakeLeaseStore([lease(1)]);
      store.outcomeErrors.push(error);
      const written: string[] = [];
      const run = await new RecoveryLoop(store, loopOptions({
        handle: async () => ({ kind, cause: null, apply: async () => { written.push("answer"); }, ifFailed: async (_session, failure) => { written.push(failure); } }),
        reportFailure: () => undefined,
      })).runOnce();
      assert.deepEqual([run.retried, written], [1, expected], `${kind}: ${error.message}`);
    }
  }
});

test("an item whose own work throws while it is written is told from a database that fails, whatever error that gives", async () => {
  const lost = new Error("Connection terminated unexpectedly");
  for (const [fails, expected] of [["work", ["threw"]], ["statement", []], ["handled statement", ["threw"]]] as const) {
    const store = new FakeLeaseStore([lease(1)]);
    const session = { query: async () => { throw lost; } };
    let completions = 0;
    store.complete = async (_lease, apply) => { completions += 1; await apply(session); return LeaseMutationResult.Applied; };
    const [written, reported]: [string[], unknown[]] = [[], []];
    const own = new TypeError("no such part");
    await new RecoveryLoop(store, loopOptions({
      handle: async () => ({
        kind: RecoveryHandlerOutcomeKind.Complete, cause: null, ifFailed: async (_session, failure) => { written.push(failure); },
        apply: async ({ query }) => {
          if (fails === "statement") await query({ text: "SELECT 1" });
          if (fails === "handled statement") await query({ text: "SELECT 1" }).catch(() => undefined);
          throw own;
        },
      }),
      reportFailure: (error) => { reported.push(error); },
    })).runOnce();
    assert.deepEqual([completions, written, reported], [1, expected, [fails === "statement" ? lost : own]], fails);
  }
});

test("reports every polling result before sleeping or starting another batch", { timeout: 10_000 }, async (context) => {
  // A loop that slept before it reports would sleep for ever, and only the limit ends the test then.
  stoppedClock(context);
  const controller = new AbortController();
  const observed: RecoveryLoopRun[] = [];
  const loop = new RecoveryLoop(
    new FakeLeaseStore([lease(1)]),
    loopOptions({ pollingDelayMs: 1_000 }),
  );

  await loop.runUntilAborted(controller.signal, (run) => {
    observed.push(run);
    controller.abort();
  });

  assert.deepEqual(observed, [{
    claimed: 1,
    completed: 1,
    retried: 0,
    permanentlyFailed: 0,
    leaseLost: 0,
    errors: 0,
  }]);
});

test("a loop that is stopped ends with the attempts under way and takes no further item of its batch", async () => {
  const controller = new AbortController();
  const observed: RecoveryLoopRun[] = [];
  const loop = new RecoveryLoop(new FakeLeaseStore([lease(1), lease(2), lease(3), lease(4)]), loopOptions({
    concurrency: 2,
    handle: async ({ itemKey }) => {
      if (itemKey[0] === 1) controller.abort();
      await wait(1);
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
    },
  }));
  await loop.runUntilAborted(controller.signal, (run) => { observed.push(run); });
  assert.deepEqual(observed.map(({ claimed, completed }) => [claimed === completed, claimed <= 2]), [[true, true]]);
});

test("propagates an observer failure without starting another batch", { timeout: 10_000 }, async (context) => {
  // A loop that kept the failure to itself would sleep for ever, and only the limit ends the test then.
  stoppedClock(context);
  let discoveryCalls = 0;
  const controller = new AbortController();
  const loop = new RecoveryLoop(
    new FakeLeaseStore([lease(1)]),
    loopOptions({
      listCandidateKeys: async () => {
        discoveryCalls += 1;
        return [Uint8Array.of(1)] as never;
      },
    }),
  );

  await assert.rejects(
    loop.runUntilAborted(controller.signal, () => {
      throw new Error("operator sink unavailable");
    }),
    /operator sink unavailable/u,
  );
  assert.equal(discoveryCalls, 1);
});
