import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { syncBuiltinESMExports } from "node:module";
import { setTimeout as wait } from "node:timers/promises";
import { test } from "node:test";

import {
  answerWithinAttempt,
  columnKey,
  LeaseMutationResult,
  PostgresqlRecoveryLeaseStore,
  RecoveryCandidatePager,
  RecoveryHandlerOutcomeKind,
  RecoveryItemGivenUpError,
  RecoveryItemRefusedError,
  RecoveryLoop,
  RecoveryQueue,
  RecoveryRaceLostError,
} from "../dist/index.js";
import type {
  ClaimFirstInput,
  EnqueueCandidatesInput,
  FailLeaseInput,
  RecoveryCandidatePage,
  RecoveryCause,
  RecoveryLease,
  RecoveryLeaseStore,
  RecoveryLoopOptions,
  RecoveryLoopRun,
  RetryLeaseInput,
  WaitingCandidate,
} from "../dist/index.js";

test("validates every loop bound before candidate discovery", () => {
  let discoveryCalls = 0;
  const options = loopOptions({
    itemDeadlineMs: 100,
    leaseDurationMs: 100,
    listCandidateKeys: async () => {
      discoveryCalls += 1;
      return [];
    },
  });
  assert.throws(
    () => new RecoveryLoop(new FakeLeaseStore([]), options),
    /itemDeadlineMs must be less than leaseDurationMs/u,
  );
  assert.equal(discoveryCalls, 0);
});

/** What a claim says beside its keys. */
const terms = { firstAttempt: false, leaseDurationMs: 1_000, workerId: Uint8Array.of(1), leaseToken: "00000000-0000-4000-8000-000000000001" };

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
  } as RecoveryLeaseStore, loopOptions(), { keys: [] });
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
  } as RecoveryLeaseStore, loopOptions(), { keys: [] });
  const next = async () => (await queue.claim(false))?.lease.itemKey[0];
  assert.deepEqual([await next(), await next(), await next()], [2, 3, undefined]);
  await wait(45);
  assert.deepEqual([await next(), await next()], [1, undefined]);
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
            return { kind: RecoveryHandlerOutcomeKind.Retry, cause: null };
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
      return { kind: RecoveryHandlerOutcomeKind.Retry, cause: null };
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

test("a list or a claim that fails stays in its family, which tries again ever later, and only a store that is none ends it", async () => {
  const slow = Object.assign(new Error("canceling statement due to statement timeout"), { code: "57014" });
  const gone = new Error("connect ECONNREFUSED");
  for (const failing of ["listNeverRead", "listCandidateKeys", "enqueueCandidates", "claimFirst"] as const) {
    const controller = new AbortController();
    const store = new FakeLeaseStore([lease(1), lease(2)]);
    const reported: unknown[] = [];
    const runs: unknown[] = [];
    const askedAt: number[] = [];
    let storeIsGone = false;
    const [claim, enqueue] = [store.claimFirst.bind(store), store.enqueueCandidates.bind(store)];
    const times = 4;
    const fails = async () => {
      askedAt.push(performance.now());
      if (askedAt.length !== times) throw slow;
    };
    store.claimFirst = async (input) => {
      if (failing === "claimFirst") await fails();
      return await claim(input);
    };
    store.enqueueCandidates = async (input) => {
      if (failing === "enqueueCandidates") await fails();
      return await enqueue(input);
    };
    await new RecoveryLoop(store, loopOptions({
      batchSize: 1, pollingDelayMs: 1, retryDelayMs: 20,
      listNeverRead: async () => { if (failing === "listNeverRead") await fails(); return [] as never; },
      listCandidateKeys: async () => { if (failing === "listCandidateKeys") await fails(); return [Uint8Array.of(1)] as never; },
      confirmStore: async () => { if (storeIsGone) throw gone; },
      reportFailure: (error) => { reported.push(error); },
    })).runUntilAborted(controller.signal, ({ completed, errors }, storeFailure, familyFailure) => {
      runs.push([completed, errors, storeFailure?.error ?? null, familyFailure?.error ?? null]);
      if (completed === 1) storeIsGone = true;
      if (errors > 0) controller.abort();
    });
    assert.deepEqual(runs, [[0, 0, null, slow], [0, 0, null, slow], [0, 0, null, slow], [1, 0, null, null], [0, 1, gone, slow]], failing);
    assert.deepEqual(reported, [slow, slow, slow, slow, gone], failing);
    const pauses = askedAt.slice(1).map((at, index) => at - askedAt[index]!);
    [19, 39, 79].forEach((least, index) => assert.ok(pauses[index]! >= least, `${failing}: pause ${String(index)} of ${String(pauses[index])} ms`));
    assert.ok(pauses[3]! < 79, `${failing}: a list that came right is asked for as before`);
  }
});

test("a family's pause stays far below the age at which its items count as too old, however long its list fails", async (context) => {
  context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
  // The loop imports the timer by its name, which follows the mocked one only so.
  syncBuiltinESMExports();
  context.after(() => {
    context.mock.timers.reset();
    syncBuiltinESMExports();
  });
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

test("a family that settled items before a claim failed rests as after a first failure", async () => {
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
  await new RecoveryLoop(store, loopOptions({
    batchSize: 2, concurrency: 1, pollingDelayMs: 1, retryDelayMs: 20,
    handle: async () => { settledAt.push(performance.now()); return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null }; },
  })).runUntilAborted(controller.signal, () => { if (settledAt.length === 5) controller.abort(); });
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

test("an item that merely could not be worked on waits the family's own delay", async () => {
  const store = new FakeLeaseStore([{ ...lease(1), attempt: 9 }, { ...lease(2), attempt: 9 }]);
  const loop = new RecoveryLoop(store, loopOptions({
    handle: async ({ itemKey }) => {
      if (itemKey[0] === 1) return { kind: RecoveryHandlerOutcomeKind.Retry, cause: null };
      throw new Error("infrastructure");
    },
  }));
  assert.equal((await loop.runOnce()).retried, 2);
  assert.deepEqual(store.retryDelaysMs, [50, 50]);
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
  const store = new FakeLeaseStore([lease(1), lease(2), lease(3), lease(4), lease(5), lease(6)]);
  const loop = new RecoveryLoop(store, loopOptions({
    reportFailure: (error) => { reported.push(error); },
    handle: async ({ itemKey }) => {
      const cause = { error: answered };
      switch (itemKey[0]) {
        case 1: throw thrown;
        case 2: return { kind: RecoveryHandlerOutcomeKind.Retry, cause };
        case 3: return { kind: RecoveryHandlerOutcomeKind.Undecided, cause };
        case 4: return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause };
        case 5: return { kind: RecoveryHandlerOutcomeKind.Fail, failureCode: "poisoned", failureEvidence: Uint8Array.of(1), cause };
        default: return { kind: RecoveryHandlerOutcomeKind.Retry, cause: null };
      }
    },
  }));
  assert.deepEqual(await loop.runOnce(), { claimed: 6, completed: 1, retried: 4, permanentlyFailed: 1, leaseLost: 0, errors: 0 });
  const givenUp = reported.pop();
  assert.deepEqual(reported.map((error) => error === thrown ? "thrown" : error === answered ? "answered" : error), ["thrown", "answered", "answered", "answered"]);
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
  const attempt = async (kind: "complete" | "retry" | "undecided" | "fail", errors: readonly Error[], confirmStore = async () => undefined) => {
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
          case "retry": return { kind: RecoveryHandlerOutcomeKind.Retry, cause: null };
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
    for (const kind of ["complete", "retry", "undecided", "fail"] as const) {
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
    [Object.assign(new Error("check"), { code: "23514" }), ["refused"]], [Object.assign(new Error("text"), { code: "22021" }), ["refused"]],
    [Object.assign(new Error("lock"), { code: "55P03" }), []], [Object.assign(new Error("shutdown"), { code: "57P01" }), []], [new Error("Connection terminated unexpectedly"), []],
  ] as const) {
    for (const kind of [RecoveryHandlerOutcomeKind.Complete, RecoveryHandlerOutcomeKind.Undecided] as const) {
      const store = new FakeLeaseStore([lease(1)]);
      store.outcomeErrors.push(error);
      const written: string[] = [];
      const run = await new RecoveryLoop(store, loopOptions({
        handle: async () => ({ kind, cause: null, apply: async () => { written.push("answer"); }, ifRefused: async () => { written.push("refused"); } }),
        reportFailure: () => undefined,
      })).runOnce();
      assert.deepEqual([run.retried, written], [1, expected], `${kind}: ${error.message}`);
    }
  }
});

test("reports every polling result before sleeping or starting another batch", async () => {
  const controller = new AbortController();
  const safetyAbort = setTimeout(() => controller.abort(), 20);
  const observed: RecoveryLoopRun[] = [];
  const loop = new RecoveryLoop(
    new FakeLeaseStore([lease(1)]),
    loopOptions({ pollingDelayMs: 1_000 }),
  );

  try {
    await loop.runUntilAborted(controller.signal, (run) => {
      observed.push(run);
      controller.abort();
    });
  } finally {
    clearTimeout(safetyAbort);
  }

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

test("propagates an observer failure without starting another batch", async () => {
  let discoveryCalls = 0;
  const controller = new AbortController();
  const safetyAbort = setTimeout(() => controller.abort(), 20);
  const loop = new RecoveryLoop(
    new FakeLeaseStore([lease(1)]),
    loopOptions({
      listCandidateKeys: async () => {
        discoveryCalls += 1;
        return [Uint8Array.of(1)];
      },
    }),
  );

  try {
    await assert.rejects(
      loop.runUntilAborted(controller.signal, () => {
        throw new Error("operator sink unavailable");
      }),
      /operator sink unavailable/u,
    );
    assert.equal(discoveryCalls, 1);
  } finally {
    clearTimeout(safetyAbort);
  }
});

test("one of four claims is for an item never read, from batch to batch, and an endless flow of them delays the others no further", async () => {
  for (const batchSize of [1, 3]) {
    const store = new QueueStore();
    const read: number[] = [];
    const known = [1, 2, 3, 4, 5];
    let newest = 100;
    const unread = [100];
    const loop = new RecoveryLoop(store, loopOptions({
      batchSize,
      listNeverRead: async () => unread.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
      listCandidateKeys: async () => [...known, ...unread].map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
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

test("an item never read is claimed first however many wait, and without a listing of its own after them", async () => {
  const order = async (listed: boolean) => {
    const read: number[] = [];
    const known = Array.from({ length: 50 }, (_, index) => index + 1);
    const page = async () => [...known, 200].map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage;
    await new RecoveryLoop(new QueueStore(), loopOptions({
      batchSize: 100, listCandidateKeys: page,
      ...(listed ? { listNeverRead: async () => [Uint8Array.of(200)] as unknown as RecoveryCandidatePage } : {}),
      handle: async ({ itemKey }) => { read.push(itemKey[0]!); return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null }; },
    })).runOnce();
    assert.equal(read.length, 51, "each once");
    return read.indexOf(200);
  };
  assert.deepEqual([await order(true), await order(false)], [0, 50]);
});

test("an item whose first reading failed waits in the round like the others, and takes no turn from the next new one", async () => {
  const read: number[] = [];
  const unread = [100];
  const loop = new RecoveryLoop(new QueueStore(), loopOptions({
    batchSize: 1,
    listNeverRead: async () => unread.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    listCandidateKeys: async () => [1, 2, 3, 4, 5, ...unread].map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
    handle: async ({ itemKey }) => {
      const id = itemKey[0]!;
      read.push(id);
      if (id === 100) return { kind: RecoveryHandlerOutcomeKind.Retry, cause: null };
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

test("items asked for and items never read have one of four claims each, and the round keeps half of them however many there are", async () => {
  for (const batchSize of [1, 3]) {
    let next = 100;
    // Each reading of either kind is followed by a new one of its kind.
    const [unread, asked] = [[100], [200]];
    const read = await readWithWishes(48, () => asked, {
      batchSize,
      listNeverRead: async () => unread.map((id) => Uint8Array.of(id)) as unknown as RecoveryCandidatePage,
      handle: async ({ itemKey: [id] }) => {
        if (id === unread[0]) unread[0] = next += 1;
        if (id === asked[0]) asked[0] = id! + 1;
        return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
      },
    });
    const kinds = read.map((id) => id >= 200 ? "asked for" : id >= 100 ? "never read" : "round");
    assert.deepEqual(kinds, kinds.map((_, index) => (["never read", "asked for", "round", "round"] as const)[index % 4]), String(batchSize));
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
      if (id === 10) return { kind: RecoveryHandlerOutcomeKind.Retry, cause: null };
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
      return { kind: RecoveryHandlerOutcomeKind.Retry, cause: null };
    },
  }));
  for (let batch = 0; batch < 2; batch += 1) await loop.runOnce();
  assert.equal(attempts, 2);
});

test("an item asked for is read out of its turn where nothing else is due", async () => {
  const asked = [8, 9];
  const read = await readWithWishes(2, () => asked, {
    listCandidateKeys: async () => [],
    handle: async () => { asked.shift(); return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null }; },
  });
  assert.deepEqual(read, [8, 9]);
});

function loopOptions(
  overrides: Partial<RecoveryLoopOptions> = {},
): RecoveryLoopOptions {
  return {
    family: "ordinary-test",
    workerId: Uint8Array.of(9),
    batchSize: 10,
    leaseDurationMs: 1_000,
    itemDeadlineMs: 100,
    retryDelayMs: 50,
    concurrency: 1,
    pollingDelayMs: 10,
    createLeaseToken: () => "00000000-0000-4000-8000-000000000001",
    listCandidateKeys: async () => [Uint8Array.of(1)],
    handle: async () => ({
      kind: RecoveryHandlerOutcomeKind.Complete,
      apply: async () => undefined,
      cause: null,
    }),
    reportFailure: () => undefined,
    ...overrides,
  };
}

function lease(id: number): RecoveryLease {
  return {
    family: "ordinary-test",
    itemKey: Uint8Array.of(id),
    leaseToken: `00000000-0000-4000-8000-${id.toString().padStart(12, "0")}`,
    workerId: Uint8Array.of(9),
    leaseExpiresAtEpochMs: 1,
    attempt: 1,
  };
}

const keyId = (key: Uint8Array): string => Buffer.from(key).toString("hex");

/** Keeps a queue as the database does: a candidate gets its place when it is first supplied and a new one after it was completed. */
class QueueStore implements RecoveryLeaseStore {
  readonly #queue: string[] = [];
  readonly #attempts = new Map<string, number>();

  async enqueueCandidates({ candidateKeys }: EnqueueCandidatesInput): Promise<readonly WaitingCandidate[]> {
    const supplied = new Map(candidateKeys.map((key) => [keyId(key), key]));
    for (const id of supplied.keys()) if (!this.#queue.includes(id)) this.#queue.push(id);
    return this.#queue.filter((id) => supplied.has(id)).map((id) => ({ itemKey: supplied.get(id)!, dueInMs: 0, attempts: this.#attempts.get(id) ?? 0 }));
  }

  async claimFirst({ itemKeys, firstAttempt }: ClaimFirstInput): Promise<RecoveryLease | null> {
    const itemKey = itemKeys.find((key) => this.#queue.includes(keyId(key)) && !(firstAttempt && this.#attempts.has(keyId(key))));
    if (itemKey === undefined) return null;
    const id = keyId(itemKey);
    this.#queue.splice(this.#queue.indexOf(id), 1);
    const attempt = (this.#attempts.get(id) ?? 0) + 1;
    this.#attempts.set(id, attempt);
    return { ...lease(1), itemKey, attempt };
  }

  async retry({ itemKey }: RecoveryLease): Promise<LeaseMutationResult> {
    this.#queue.push(keyId(itemKey));
    return LeaseMutationResult.Applied;
  }

  async complete({ itemKey }: RecoveryLease, apply: Parameters<RecoveryLeaseStore["complete"]>[1]): Promise<LeaseMutationResult> {
    this.#attempts.delete(keyId(itemKey));
    await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
    return LeaseMutationResult.Applied;
  }

  applyWhileOwned = async () => assert.fail("no intermediate write");
  fail = async () => assert.fail("no failure");
}

/** Leases each of `leases` once, whatever was listed. */
class FakeLeaseStore implements RecoveryLeaseStore {
  readonly #leases: RecoveryLease[];
  claimOpen = false;
  /** The transactions of outcomes under way, and how many were begun in all. */
  outcomeTransactions = 0;
  outcomeWrites = 0;
  maximumOutcomeTransactions = 0;
  readonly intermediateLeaseTokens: string[] = [];
  readonly retryDelaysMs: number[] = [];
  readonly failures: FailLeaseInput[] = [];
  /** What the next transactions of outcomes fail with. */
  readonly outcomeErrors: Error[] = [];

  constructor(leases: readonly RecoveryLease[]) {
    this.#leases = [...leases];
  }

  async enqueueCandidates(): Promise<readonly WaitingCandidate[]> {
    return this.#leases.map(({ itemKey, attempt }) => ({ itemKey, dueInMs: 0, attempts: attempt - 1 }));
  }

  async claimFirst({ itemKeys }: ClaimFirstInput): Promise<RecoveryLease | null> {
    this.claimOpen = true;
    await Promise.resolve();
    this.claimOpen = false;
    const place = this.#leases.findIndex((held) => itemKeys.some((key) => keyId(key) === keyId(held.itemKey)));
    return place < 0 ? null : this.#leases.splice(place, 1)[0]!;
  }

  async complete(
    _lease: RecoveryLease,
    apply: Parameters<RecoveryLeaseStore["complete"]>[1],
  ): Promise<LeaseMutationResult> {
    return await this.#inOutcomeTransaction(async () => {
      await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
    });
  }

  async applyWhileOwned(
    claimed: RecoveryLease,
    apply: Parameters<RecoveryLeaseStore["applyWhileOwned"]>[1],
  ): Promise<LeaseMutationResult> {
    this.intermediateLeaseTokens.push(claimed.leaseToken);
    return await this.#inOutcomeTransaction(async () => {
      await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
    });
  }

  async retry(
    _lease: RecoveryLease,
    { retryDelayMs, apply }: RetryLeaseInput,
  ): Promise<LeaseMutationResult> {
    this.retryDelaysMs.push(retryDelayMs);
    return await this.#inOutcomeTransaction(async () => {
      await apply?.({ query: async () => ({ rows: [], rowCount: 0 }) });
    });
  }

  async fail(
    _lease: RecoveryLease,
    input: FailLeaseInput,
  ): Promise<LeaseMutationResult> {
    this.failures.push(input);
    return await this.#inOutcomeTransaction(async () => undefined);
  }

  async #inOutcomeTransaction(run: () => Promise<void>): Promise<LeaseMutationResult> {
    this.outcomeTransactions += 1;
    this.outcomeWrites += 1;
    this.maximumOutcomeTransactions = Math.max(
      this.maximumOutcomeTransactions,
      this.outcomeTransactions,
    );
    try {
      const refused = this.outcomeErrors.shift();
      if (refused !== undefined) throw refused;
      await run();
      return LeaseMutationResult.Applied;
    } finally {
      this.outcomeTransactions -= 1;
    }
  }
}
