import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlQuery,
  PostgresqlQueryResult,
  PostgresqlRow,
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  runPostgresqlMigrations,
} from "@bpmn-lean/platform-postgresql-runtime/migrations";
import {
  LeaseMutationResult,
  PostgresqlRecoveryLeaseStore,
  RecoveryQueue,
} from "@bpmn-lean/platform-recovery-runtime";
import type {
  RecoveryLease,
} from "@bpmn-lean/platform-recovery-runtime";

import { claimDue } from "./claim-due.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL recovery leases require the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const firstRuntime = createTestRuntime(baseUrl, "recovery-first");
  const secondRuntime = createTestRuntime(baseUrl, "recovery-second");
  let migrationPrefixDirectory: string | undefined;

  before(async () => {
    migrationPrefixDirectory = await createMigrationPrefixThrough0005();
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      migrationDirectories: [migrationPrefixDirectory],
    });
  });

  test("migration 0006 advances only the exact singleton epoch-1 prefix", async () => {
    assert.equal(await schemaEpoch(firstRuntime), 1);

    await firstRuntime.query({
      text: "DELETE FROM bpmn_platform_meta.schema_epoch WHERE singleton = true",
    });
    await assert.rejects(
      executeRecoveryMigrationSql(firstRuntime),
      /unexpected schema epoch/u,
    );
    await firstRuntime.query({
      text: `
        INSERT INTO bpmn_platform_meta.schema_epoch (singleton, epoch)
        VALUES (true, 1)
      `,
    });

    await firstRuntime.query({
      text: `
        ALTER TABLE bpmn_platform_meta.schema_epoch
        DROP CONSTRAINT schema_epoch_epoch_check
      `,
    });
    await firstRuntime.query({
      text: `
        ALTER TABLE bpmn_platform_meta.schema_epoch
        ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch IN (1, 2))
      `,
    });
    await firstRuntime.query({
      text: "UPDATE bpmn_platform_meta.schema_epoch SET epoch = 2 WHERE singleton = true",
    });
    await assert.rejects(
      executeRecoveryMigrationSql(firstRuntime),
      /unexpected schema epoch/u,
    );
    await firstRuntime.query({
      text: "UPDATE bpmn_platform_meta.schema_epoch SET epoch = 1 WHERE singleton = true",
    });
    await firstRuntime.query({
      text: `
        ALTER TABLE bpmn_platform_meta.schema_epoch
        DROP CONSTRAINT schema_epoch_epoch_check
      `,
    });
    await assert.rejects(
      executeRecoveryMigrationSql(firstRuntime),
      /schema_epoch_epoch_check/u,
    );
    await firstRuntime.query({
      text: `
        ALTER TABLE bpmn_platform_meta.schema_epoch
        ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 1)
      `,
    });

    assert.ok(migrationPrefixDirectory !== undefined);
    await applyRecoveryMigration(baseUrl, migrationPrefixDirectory);
    assert.equal(await schemaEpoch(firstRuntime), 6);
    await firstRuntime.query({
      text: `
        CREATE TABLE IF NOT EXISTS bpmn_platform.recovery_test_witness (
          witness_id text PRIMARY KEY
        )
      `,
    });
  });

  after(async () => {
    await Promise.all([firstRuntime.close(), secondRuntime.close()]);
    if (migrationPrefixDirectory !== undefined) {
      await rm(migrationPrefixDirectory, { recursive: true, force: true });
    }
  });

  test("two independent runtimes deterministically grant one current lease", async () => {
    await reset(firstRuntime);
    const seedStore = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const key = Uint8Array.of(0, 1, 0, 255);
    const [seed] = await claimDue(seedStore, claim("shared", [key], "seed"));
    assert.ok(seed);
    await seedStore.retry(seed, { retryDelayMs: 0 });

    const barrier = new QueryBarrier(2);
    const first = new PostgresqlRecoveryLeaseStore(withClaimBarrier(firstRuntime, barrier));
    const second = new PostgresqlRecoveryLeaseStore(withClaimBarrier(secondRuntime, barrier));
    const [firstClaims, secondClaims] = await Promise.all([
      claimDue(first, {
        ...claim("shared", [key], "worker-a"),
        leaseDurationMs: 30_000,
      }),
      claimDue(second, {
        ...claim("shared", [key], "worker-b"),
        leaseDurationMs: 30_000,
      }),
    ]);

    assert.equal(firstClaims.length + secondClaims.length, 1);
    const winner = firstClaims[0] ?? secondClaims[0];
    assert.ok(winner);
    assert.equal(winner.attempt, 2);
    await seedStore.complete(winner, async () => undefined);
  });

  test("database-clock expiry permits reclaim and rejects stale completion atomically", async () => {
    await reset(firstRuntime);
    const first = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const second = new PostgresqlRecoveryLeaseStore(secondRuntime);
    // Exclusion and expiry need separate leases: one lease short enough to wait out can also expire during a stalled
    // host's next statement.
    const heldKey = Uint8Array.of(2, 0, 3);
    const [held] = await claimDue(first, {
      ...claim("expiry", [heldKey], "worker-a"),
      leaseDurationMs: 30_000,
    });
    assert.ok(held);
    assert.deepEqual(
      await claimDue(second, claim("expiry", [heldKey], "worker-b")),
      [],
    );

    const key = Uint8Array.of(2, 0, 2);
    const [workerA] = await claimDue(first, {
      ...claim("expiry", [key], "worker-a"),
      leaseDurationMs: 100,
    });
    assert.ok(workerA);

    await firstRuntime.query({ text: "SELECT pg_sleep(0.12)" });
    const [workerB] = await claimDue(second, claim("expiry", [key], "worker-b"));
    assert.ok(workerB);
    assert.equal(workerB.attempt, 2);

    let staleApplyCalls = 0;
    assert.equal(
      await first.complete(workerA, async (session) => {
        staleApplyCalls += 1;
        await insertWitness(session, "stale");
      }),
      LeaseMutationResult.LeaseLost,
    );
    assert.equal(staleApplyCalls, 0);
    assert.equal(await witnessCount(firstRuntime), 0);

    await assert.rejects(
      second.complete(workerB, async (session) => {
        await insertWitness(session, "rolled-back");
        throw new Error("rollback outcome");
      }),
      /rollback outcome/u,
    );
    assert.equal(await witnessCount(firstRuntime), 0);
    assert.equal(
      await second.complete(workerB, async (session) => {
        await insertWitness(session, "current");
      }),
      LeaseMutationResult.Applied,
    );
    assert.equal(await witnessCount(firstRuntime), 1);
  });

  test("an item that stays open commits its domain work with the lease's return, or neither", async () => {
    await reset(firstRuntime);
    const store = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const key = Uint8Array.of(5, 0, 251);
    const claimOne = async () => (await claimDue(store, claim("undecided", [key], "undecided-worker")))[0];
    const first = await claimOne();
    assert.ok(first);
    await assert.rejects(store.retry(first, {
      retryDelayMs: 0,
      apply: async (session) => {
        await insertWitness(session, "rolled-back");
        throw new Error("domain work failed");
      },
    }), /domain work failed/u);
    assert.equal(await witnessCount(firstRuntime), 0);
    assert.deepEqual(await claimDue(store, claim("undecided", [key], "undecided-worker")), []);

    const apply = async (session: PostgresqlSession) => { await insertWitness(session, "undecided"); };
    assert.equal(await store.retry(first, { retryDelayMs: 0, apply }), LeaseMutationResult.Applied);
    assert.equal(await witnessCount(firstRuntime), 1);
    assert.equal(await store.retry(first, { retryDelayMs: 0, apply }), LeaseMutationResult.LeaseLost);
    assert.equal(await witnessCount(firstRuntime), 1);
    assert.equal((await claimOne())?.attempt, 2);
  });

  test("preserves supplied order, byte identity, retry delay, attempts, and permanent exclusion", async () => {
    await reset(firstRuntime);
    const store = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const firstKey = Uint8Array.of(3, 0, 255);
    const secondKey = Uint8Array.of(1, 0, 254);
    const thirdKey = Uint8Array.of(2, 0, 253);
    const workerId = Uint8Array.of(9, 0, 8);
    const claimPromise = claimDue(store, {
      ...claim("ordered", [firstKey, secondKey, thirdKey], "unused"),
      batchSize: 2,
      workerId,
    });
    firstKey.fill(99);
    workerId.fill(99);
    const leases = await claimPromise;
    assert.deepEqual(
      leases.map((lease) => [...lease.itemKey]),
      [[3, 0, 255], [1, 0, 254]],
    );
    assert.deepEqual([...leases[0]!.workerId], [9, 0, 8]);

    const retried = detachedLease(leases[0]!);
    leases[0]!.itemKey.fill(77);
    leases[0]!.workerId.fill(77);
    assert.equal(
      await store.retry(retried, { retryDelayMs: 100 }),
      LeaseMutationResult.Applied,
    );
    // The not-yet-due check has its own item, whose delay no stalled host can outlast.
    const delayedKey = Uint8Array.of(7, 0, 249);
    const [delayed] = await claimDue(store, claim("ordered", [delayedKey], "retry-worker"));
    assert.ok(delayed);
    assert.equal(
      await store.retry(delayed, { retryDelayMs: 30_000 }),
      LeaseMutationResult.Applied,
    );
    assert.deepEqual(
      await claimDue(store, claim("ordered", [delayedKey], "retry-worker")),
      [],
    );
    await firstRuntime.query({ text: "SELECT pg_sleep(0.12)" });
    const [secondAttempt] = await claimDue(store, claim("ordered", [retried.itemKey], "retry-worker"));
    assert.ok(secondAttempt);
    assert.equal(secondAttempt.attempt, 2);
    assert.equal(
      await store.fail(secondAttempt, {
        failureCode: "permanent",
        failureEvidence: Uint8Array.of(0, 255, 0),
      }),
      LeaseMutationResult.Applied,
    );
    const failedRow = await firstRuntime.query<
      PostgresqlRow & Readonly<{
        state: string;
        failure_code: string;
        failure_evidence: Uint8Array;
      }>
    >({
      text: `
        SELECT state, failure_code, failure_evidence
        FROM bpmn_platform.recovery_leases
        WHERE family = $1 AND item_key = $2
      `,
      values: ["ordered", Buffer.from(retried.itemKey)],
    });
    assert.equal(failedRow.rows[0]?.state, "failed");
    assert.equal(failedRow.rows[0]?.failure_code, "permanent");
    assert.deepEqual(
      [...(failedRow.rows[0]?.failure_evidence ?? [])],
      [0, 255, 0],
    );

    const unrelatedKey = Uint8Array.of(4, 0, 252);
    const [unrelated] = await claimDue(store, claim("ordered", [retried.itemKey, unrelatedKey], "other-worker", 1));
    assert.ok(unrelated);
    assert.deepEqual([...unrelated.itemKey], [...unrelatedKey]);
    assert.deepEqual(
      await claimDue(store, claim("ordered", [retried.itemKey], "other-worker")),
      [],
    );
    const [otherFamily] = await claimDue(store, claim("other-family", [Uint8Array.of(0, 7, 0)], "family-worker", 1));
    assert.ok(otherFamily);
    await store.complete(unrelated, async () => undefined);
    await store.complete(leases[1]!, async () => undefined);
    await store.complete(otherFamily, async () => undefined);
  });

  test("every candidate is claimed in turn although each stays a candidate and the batch holds fewer", async () => {
    await reset(firstRuntime);
    const store = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const keys = [Uint8Array.of(1), Uint8Array.of(2), Uint8Array.of(3)];
    const claimed: number[] = [];
    for (let round = 0; round < 6; round += 1) {
      const [lease] = await claimDue(store, claim("rounds", keys, "worker", 1));
      assert.ok(lease);
      claimed.push(lease.itemKey[0]!);
      await store.complete(lease, async () => undefined);
    }
    assert.deepEqual(claimed, [1, 2, 3, 1, 2, 3]);
  });

  test("items asked for are taken in the order of the asking and only for their first attempt, also one that has no row yet", async () => {
    await reset(firstRuntime);
    const store = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const [round, asked] = [[1, 2, 3], [9, 7, 3, 6]].map((ids) => ids.map((id) => Uint8Array.of(id))) as [Uint8Array[], Uint8Array[]];
    for (const lease of await claimDue(store, claim("asked", round, "seed"))) await store.retry(lease, { retryDelayMs: 0 });
    const next = async (retryDelayMs?: number) => {
      const claimed = await (await RecoveryQueue.openAsked(store, { ...claim("asked", asked, "worker"), leaseDurationMs: 30_000 }, asked)).claimUntried();
      if (claimed !== null && retryDelayMs !== undefined) await store.retry(claimed, { retryDelayMs });
      return claimed?.itemKey[0];
    };
    assert.deepEqual([await next(0), await next(60_000), await next(), await next()], [9, 7, 6, undefined], "6 is under way, and 3 had an attempt");
    const rest = await claimDue(store, claim("asked", [...round, ...asked.filter(([id]) => id !== 3)], "worker"));
    assert.deepEqual(rest.map(({ itemKey }) => itemKey[0]), [1, 2, 3, 9], "9 waits behind the others after its attempt, and 7 for its pause");
  });

  test("two Workers with the same order share its items, and what one held when it died is taken after its lease", async () => {
    await reset(firstRuntime);
    const keys = Array.from({ length: 60 }, (_, index) => Uint8Array.of(index));
    const open = async (runtime: PostgresqlRuntime, worker: string, leaseDurationMs: number, some = keys) =>
      await RecoveryQueue.open(new PostgresqlRecoveryLeaseStore(runtime), { ...claim("shared-round", some, worker), leaseDurationMs }, some);
    const queues = [await open(firstRuntime, "worker-a", 30_000), await open(secondRuntime, "worker-b", 30_000)];
    const store = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const taken = await Promise.all(queues.map(async (queue) => {
      const own: number[] = [];
      for (let claimed = await queue.claim(); claimed !== null; claimed = await queue.claim()) {
        own.push(claimed.itemKey[0]!);
        await store.complete(claimed, async () => undefined);
      }
      return own;
    }));
    assert.deepEqual(taken.flat().toSorted((left, right) => left - right), keys.map(([id]) => id), "each once");
    for (const own of taken) assert.deepEqual(own, own.toSorted((left, right) => left - right), "in the order of the round");

    const some = keys.slice(0, 3);
    const dying = await open(firstRuntime, "worker-a", 100, some);
    assert.ok(await dying.claim());
    const heir = await open(secondRuntime, "worker-b", 30_000, some);
    assert.deepEqual([(await heir.claim())?.itemKey[0], (await heir.claim())?.itemKey[0]], [1, 2], "what it had not begun is free at once");
    await firstRuntime.query({ text: "SELECT pg_sleep(0.12)" });
    const inherited = await heir.claim();
    assert.deepEqual([inherited?.itemKey[0], inherited?.attempt, inherited?.leftBehind], [0, 2, true]);
    assert.ok(inherited);
    await store.retry(inherited, { retryDelayMs: 0 });
    const [again] = await claimDue(store, claim("shared-round", some.slice(0, 1), "worker-a"));
    assert.deepEqual([again?.attempt, again?.leftBehind], [3, undefined], "an attempt that gave the item back left nothing behind");
  });

  test("after the clock of the database was put back by an hour nothing waits for that hour, and a pause from since then still does", async () => {
    await reset(firstRuntime);
    const store = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const [paused, left, listed, waiting, fresh, daily] = [1, 2, 3, 4, 5, 6].map((id) => Uint8Array.of(id)) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array];
    const terms = (keys: readonly Uint8Array[]) => ({ ...claim("put-back", keys, "worker"), leaseDurationMs: 30_000 });
    const seeded = await claimDue(store, terms([paused, left, waiting, daily]));
    for (const lease of seeded) if (lease.itemKey[0] !== 2) await store.retry(lease, { retryDelayMs: 60_000 });
    await store.enqueueCandidates({ family: "put-back", candidateKeys: [listed] });
    await firstRuntime.query({
      text: "UPDATE bpmn_platform.recovery_leases SET next_attempt_at = next_attempt_at + interval '1 hour', lease_expires_at = lease_expires_at + interval '1 hour' WHERE item_key = ANY($1::bytea[])",
      values: [[paused, left, listed, daily].map((key) => Buffer.from(key))],
    });
    const longPauses = { ...terms([daily]), longestItemPauseMs: 86_400_000 };
    assert.deepEqual(await claimDue(store, longPauses), [], "a family whose pauses may be a day long");

    const claimed = await claimDue(store, terms([fresh, listed, waiting, left, paused]));
    assert.deepEqual(claimed.map(({ itemKey, attempt }) => [itemKey[0], attempt]), [[3, 1], [2, 2], [1, 2], [5, 1]], "what waited before comes first");
    assert.equal(await store.complete(seeded.find(({ itemKey }) => itemKey[0] === 2)!, async () => { assert.fail("a lost lease applies nothing"); }), LeaseMutationResult.LeaseLost);
  });

  test("a claim reads no more pages with 1,000 items waiting than with 100", async (context) => {
    const pages: number[] = [];
    for (const waiting of [100, 1_000]) {
      await reset(firstRuntime);
      const keys = Array.from({ length: waiting }, (_, index) => Buffer.from(`instance-${String(index).padStart(6, "0")}`));
      const asked: PostgresqlQuery[] = [];
      const observed = {
        transaction: async <Result>(run: (session: PostgresqlSession) => Promise<Result>) => await firstRuntime.transaction(run),
        query: async (query: PostgresqlQuery) => { asked.push(query); return { rows: [], rowCount: 0 }; },
      } as unknown as PostgresqlRuntime;
      const queue = await RecoveryQueue.open(new PostgresqlRecoveryLeaseStore(observed), claim("pages", keys, "worker"), keys);
      await firstRuntime.query({ text: "VACUUM (ANALYZE) bpmn_platform.recovery_leases" });
      assert.equal(await queue.claim(), null);
      assert.equal(asked.reduce((sum, { values }) => sum + (values![1] as unknown[]).length, 0), waiting, "each waiting item is offered once");
      const [plan] = (await firstRuntime.query({ text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${asked[0]!.text}`, values: asked[0]!.values! })).rows;
      const { Plan: root } = (plan!["QUERY PLAN"] as [{ Plan: Readonly<Record<string, number>> }])[0];
      pages.push(root["Shared Hit Blocks"]! + root["Shared Read Blocks"]!);
    }
    context.diagnostic(JSON.stringify({ evidence: "recovery-claim-pages", at100: pages[0], at1000: pages[1] }));
    // Some pages for each of the few items it offers, however it finds them; with every waiting item they would be thousands.
    assert.ok(pages[1]! <= pages[0]! + 60, `${String(pages[1])} pages instead of ${String(pages[0])}`);
  });

  test("a batch deletes the rows nobody asked for in a day, and no other", async () => {
    await reset(firstRuntime);
    const store = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const other = new PostgresqlRecoveryLeaseStore(secondRuntime);
    const [decided, died, waiting, recent, failed, candidate, locked] = [1, 2, 3, 4, 5, 6, 7].map((id) => Uint8Array.of(id));
    const seeded = await claimDue(store, claim("old", [decided!, died!, waiting!, recent!, failed!, candidate!, locked!], "seed"));
    for (const lease of seeded) {
      if (lease.itemKey[0] === 5) await store.fail(lease, { failureCode: "kept", failureEvidence: Uint8Array.of(1) });
      else if (lease.itemKey[0] !== 2) await store.retry(lease, { retryDelayMs: lease.itemKey[0] === 3 ? 60_000 : 0 });
    }
    const [elsewhere] = await claimDue(store, claim("other", [decided!], "seed"));
    await store.retry(elsewhere!, { retryDelayMs: 0 });
    await firstRuntime.query({
      text: `
        UPDATE bpmn_platform.recovery_leases
        SET next_attempt_at = next_attempt_at - interval '25 hours',
            lease_expires_at = lease_expires_at - interval '25 hours'
        WHERE item_key = ANY($1::bytea[])
      `,
      values: [[decided!, died!, candidate!, locked!].map((key) => Buffer.from(key))],
    });

    const next = Uint8Array.of(8);
    await firstRuntime.transaction(async (session) => {
      await session.query({
        text: "SELECT 1 FROM bpmn_platform.recovery_leases WHERE family = 'old' AND item_key = $1 FOR UPDATE",
        values: [Buffer.from(locked!)],
      });
      const [claimed] = await claimDue(other, claim("old", [candidate!, next], "worker", 1));
      assert.deepEqual([...claimed!.itemKey], [6], "a candidate that waited a day keeps its place");
      assert.equal(claimed!.attempt, 2);
    });
    assert.deepEqual(await retained("old"), [3, 4, 5, 6, 7, 8]);
    assert.deepEqual(await retained("other"), [1], "a family deletes its own rows alone");

    // An owner that returns after its row is gone has lost its lease.
    const stale = seeded.find(({ itemKey }) => itemKey[0] === 2)!;
    assert.equal(await store.complete(stale, async () => { assert.fail("a lost lease applies nothing"); }), LeaseMutationResult.LeaseLost);
    const [again] = await claimDue(store, claim("old", [died!], "worker"));
    assert.equal(again?.attempt, 1, "a deleted item that is a candidate after all is claimed as a new one");
    assert.deepEqual(await retained("old"), [2, 3, 4, 5, 6, 8]);
  });

  async function retained(family: string): Promise<readonly number[]> {
    const result = await firstRuntime.query<PostgresqlRow & Readonly<{ item_key: Uint8Array }>>({
      text: "SELECT item_key FROM bpmn_platform.recovery_leases WHERE family = $1 ORDER BY item_key",
      values: [family],
    });
    return result.rows.map((row) => row.item_key[0]!);
  }

  test("two Workers that find the same new items in opposite orders both enter them, and neither ends the other's", { timeout: 20_000 }, async () => {
    await reset(firstRuntime);
    const [first, middle, last] = ["a", "m", "z"].map((name) => Buffer.from(name)) as [Buffer, Buffer, Buffer];
    const [entered, goesOn] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
    // Whoever enters the middle item holds both Workers there, each with the items that it has entered before.
    const holder = firstRuntime.transaction(async (session) => {
      await session.query({
        text: `
          INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, next_attempt_at, attempt_count)
          VALUES ('same-new-items', $1, 'ready', clock_timestamp(), 0)
        `,
        values: [middle],
      });
      entered.resolve();
      await goesOn.promise;
    });
    await Promise.race([entered.promise, holder]);
    const enter = async (runtime: PostgresqlRuntime, candidateKeys: readonly Buffer[]): Promise<readonly string[]> =>
      (await new PostgresqlRecoveryLeaseStore(runtime).enqueueCandidates({ family: "same-new-items", candidateKeys, sparesAbandoned: true, longestWaitMs: 1_000 }))
        .map(({ itemKey }) => Buffer.from(itemKey).toString()).sort();
    const both = Promise.all([enter(firstRuntime, [first, middle, last]), enter(secondRuntime, [last, middle, first])]);
    both.catch(() => undefined);
    try {
      await waitUntilLocked(firstRuntime, 2);
    } finally {
      goesOn.resolve();
    }
    await holder;
    assert.deepEqual(await both, [["a", "m", "z"], ["a", "m", "z"]]);
  });

  test("a locked first candidate cannot block an unrelated candidate", async () => {
    await reset(firstRuntime);
    const store = new PostgresqlRecoveryLeaseStore(firstRuntime);
    const contender = new PostgresqlRecoveryLeaseStore(secondRuntime);
    const lockedKey = Uint8Array.of(5);
    const freeKey = Uint8Array.of(6);
    const seeded = await claimDue(store, claim("locks", [lockedKey, freeKey], "seed", 2));
    for (const lease of seeded) {
      await store.retry(lease, { retryDelayMs: 0 });
    }

    let releaseLock: (() => void) | undefined;
    let reportLocked: (() => void) | undefined;
    const locked = new Promise<void>((resolve) => {
      reportLocked = resolve;
    });
    const release = new Promise<void>((resolve) => {
      releaseLock = resolve;
    });
    const lockTransaction = firstRuntime.transaction(async (session) => {
      await session.query({
        text: `
          SELECT item_key FROM bpmn_platform.recovery_leases
          WHERE family = $1 AND item_key = $2
          FOR UPDATE
        `,
        values: ["locks", Buffer.from(lockedKey)],
      });
      reportLocked?.();
      await release;
    });
    await locked;

    const [claimed] = await claimDue(contender, claim("locks", [lockedKey, freeKey], "contender", 1));
    assert.ok(claimed);
    assert.deepEqual([...claimed.itemKey], [...freeKey]);
    releaseLock?.();
    await lockTransaction;
    await contender.complete(claimed, async () => undefined);
  });

  test("relational state and safe-attempt constraints reject corrupt rows", async () => {
    await reset(firstRuntime);
    await assert.rejects(
      firstRuntime.query({
        text: `
          INSERT INTO bpmn_platform.recovery_leases (
            family, item_key, state, next_attempt_at, attempt_count
          ) VALUES ($1, $2, 'leased', clock_timestamp(), 0)
        `,
        values: ["corrupt", Buffer.from([1])],
      }),
      /recovery_leases_state_shape/u,
    );
    await assert.rejects(
      firstRuntime.query({
        text: `
          INSERT INTO bpmn_platform.recovery_leases (
            family, item_key, state, next_attempt_at, attempt_count
          ) VALUES ($1, $2, 'ready', clock_timestamp(), 9007199254740992)
        `,
        values: ["corrupt", Buffer.from([2])],
      }),
      /recovery_leases_attempt_bounds/u,
    );
  });
}

function claim(
  family: string,
  candidateKeys: readonly Uint8Array[],
  worker: string,
  batchSize = 10,
) {
  return {
    family,
    candidateKeys,
    batchSize,
    leaseDurationMs: 1_000,
    workerId: new TextEncoder().encode(worker),
    createLeaseToken: randomUUID,
  };
}

function detachedLease(lease: RecoveryLease): RecoveryLease {
  return {
    ...lease,
    itemKey: Uint8Array.from(lease.itemKey),
    workerId: Uint8Array.from(lease.workerId),
  };
}

async function reset(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({
    text: `
      TRUNCATE
        bpmn_platform.recovery_test_witness,
        bpmn_platform.recovery_leases
    `,
  });
}

/** Ends once so many sessions of this database wait for a lock. */
async function waitUntilLocked(runtime: PostgresqlRuntime, sessions: number): Promise<void> {
  for (let attempt = 0; attempt < 500; attempt += 1) {
    const { rows } = await runtime.query<PostgresqlRow & Readonly<{ waiting: string }>>({
      text: "SELECT count(*) AS waiting FROM pg_stat_activity WHERE datname = current_database() AND wait_event_type = 'Lock'",
    });
    if (Number(rows[0]?.waiting) >= sessions) return;
    await new Promise((resolve) => { setTimeout(resolve, 10); });
  }
  throw new Error(`no ${String(sessions)} sessions waited for a lock`);
}

async function insertWitness(
  session: PostgresqlSession,
  witnessId: string,
): Promise<void> {
  await session.query({
    text: "INSERT INTO bpmn_platform.recovery_test_witness (witness_id) VALUES ($1)",
    values: [witnessId],
  });
}

async function witnessCount(runtime: PostgresqlRuntime): Promise<number> {
  const result = await runtime.query<PostgresqlRow & Readonly<{ count: string }>>({
    text: "SELECT count(*)::text AS count FROM bpmn_platform.recovery_test_witness",
  });
  return Number(result.rows[0]?.count);
}

async function schemaEpoch(runtime: PostgresqlRuntime): Promise<number | undefined> {
  const result = await runtime.query<PostgresqlRow & Readonly<{ epoch: number }>>({
    text: "SELECT epoch FROM bpmn_platform_meta.schema_epoch WHERE singleton = true",
  });
  return result.rows[0]?.epoch;
}

async function applyRecoveryMigration(
  connectionString: string,
  migrationPrefixDirectory: string,
): Promise<void> {
  // This package's later migration needs the other packages' ones between.
  await copyFile(leaseMigrationPath, join(migrationPrefixDirectory, basename(leaseMigrationPath)));
  await runPostgresqlMigrations({ connectionString, migrationDirectories: [migrationPrefixDirectory] });
}

const leaseMigrationPath = fileURLToPath(new URL(
  "../../migrations/0006_recovery-leases__f09ab3db8bea84936c0695601288a26b01ba2268b6db00df82c8f9ca8baeceb9.sql",
  import.meta.url,
));

async function createMigrationPrefixThrough0005(): Promise<string> {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-recovery-prefix-"));
  const paths = [
    fileURLToPath(new URL(
      "../../../artifact-store/migrations/0001_artifact-store__2c11c29d4b0093575693e0c4986d40eca958e3b42a0860484fe2be82abbd0a28.sql",
      import.meta.url,
    )),
    fileURLToPath(new URL(
      "../../../../modules/definitions/migrations/0002_definitions__42024e51f714ff4b391589bd0457a407ec1549848fe108b08d4d37bf13805302.sql",
      import.meta.url,
    )),
    fileURLToPath(new URL(
      "../../../../modules/operate/migrations/0003_operate__6ca859cfc09c957bfa8a864724f53ca5cb95fa5eccdad2d3fbbb58fb2cee02ed.sql",
      import.meta.url,
    )),
    fileURLToPath(new URL(
      "../../../../modules/work/migrations/0004_work__72d8506b3ff9553dba17e54679cc4793432863d1052eb8f4fc213b78e8abee61.sql",
      import.meta.url,
    )),
    fileURLToPath(new URL(
      "../../../audit/migrations/0005_audit__df6b5d0e263678efefd23f2c92215d79d08634ac7fe0188386ff11e43f3878de.sql",
      import.meta.url,
    )),
  ];
  for (const path of paths) {
    await copyFile(path, join(directory, basename(path)));
  }
  return directory;
}

async function executeRecoveryMigrationSql(runtime: PostgresqlRuntime): Promise<void> {
  const sql = await readFile(leaseMigrationPath, "utf8");
  await runtime.transaction(async (session) => {
    await session.query({ text: sql });
  });
}

function createTestRuntime(
  connectionString: string,
  applicationName: string,
): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName,
    maxConnections: 8,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000,
    lockTimeoutMs: 3_000,
    idleInTransactionSessionTimeoutMs: 5_000,
  });
}

class QueryBarrier {
  readonly #required: number;
  #arrivals = 0;
  readonly #released: Promise<void>;
  #release: (() => void) | undefined;

  constructor(required: number) {
    this.#required = required;
    this.#released = new Promise<void>((resolve) => {
      this.#release = resolve;
    });
  }

  async arrive(): Promise<void> {
    this.#arrivals += 1;
    if (this.#arrivals === this.#required) {
      this.#release?.();
    }
    await this.#released;
  }
}

function withClaimBarrier(
  runtime: PostgresqlRuntime,
  barrier: QueryBarrier,
): PostgresqlRuntime {
  return {
    query: async <Row extends PostgresqlRow = PostgresqlRow>(
      query: PostgresqlQuery,
    ): Promise<PostgresqlQueryResult<Row>> => {
      if (query.text.includes("recovery:claim-first")) await barrier.arrive();
      return await runtime.query<Row>(query);
    },
    transaction: async <Result>(
      run: (session: PostgresqlSession) => Promise<Result>,
    ): Promise<Result> => await runtime.transaction(run),
    withDedicatedSession: async <Result>(
      run: (session: PostgresqlSession) => Promise<Result>,
    ): Promise<Result> => await runtime.withDedicatedSession(run),
    databaseClockEpochMs: async (): Promise<number> => await runtime.databaseClockEpochMs(),
    close: async (): Promise<void> => await runtime.close(),
  };
}
