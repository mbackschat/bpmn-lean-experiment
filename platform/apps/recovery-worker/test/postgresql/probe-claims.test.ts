/** A measurement, never to be merged: what the claims of one round cost over 100, 500 and 1,000 due items, before and after. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, test } from "node:test";

import type { PostgresqlQuery, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlRecoveryLeaseStore, RecoveryQueue } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryLease } from "@bpmn-lean/platform-recovery-runtime";

import { snapshotDatabase } from "./support/snapshot-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const part = process.env.BPMN_PROBE_PART;
const [which, size, each] = (part ?? "").split("-");

const formerInsert = `
          INSERT INTO bpmn_platform.recovery_leases (
            family, item_key, state, next_attempt_at, attempt_count
          )
          SELECT $1, candidate.item_key, 'ready', clock_timestamp(), 0
          FROM unnest($2::bytea[]) AS candidate(item_key)
          ON CONFLICT (family, item_key) DO NOTHING
`;
const formerSelect = `
          /* recovery:select-candidates */
          WITH candidates AS (
            SELECT candidate.item_key, candidate.supplied_order
            FROM unnest($2::bytea[]) WITH ORDINALITY
              AS candidate(item_key, supplied_order)
          )
          SELECT lease.item_key
          FROM candidates
          JOIN bpmn_platform.recovery_leases AS lease
            ON lease.family = $1 AND lease.item_key = candidates.item_key
          WHERE
            (lease.state = 'ready' AND lease.next_attempt_at <= clock_timestamp())
            OR (lease.state = 'leased' AND lease.lease_expires_at <= clock_timestamp())
          ORDER BY
            (candidates.item_key = ANY($4::bytea[]) AND lease.attempt_count = 0) = $5::boolean DESC,
            coalesce(lease.next_attempt_at, lease.lease_expires_at), candidates.supplied_order
          LIMIT $3
          FOR UPDATE OF lease SKIP LOCKED
`;
const formerUpdate = `
            UPDATE bpmn_platform.recovery_leases
            SET
              state = 'leased',
              lease_token = $3::uuid,
              worker_id = $4,
              lease_expires_at = clock_timestamp() + ($5 * interval '1 millisecond'),
              next_attempt_at = NULL,
              attempt_count = attempt_count + 1,
              failure_code = NULL,
              failure_evidence = NULL
            WHERE family = $1 AND item_key = $2
            RETURNING
              floor(extract(epoch FROM lease_expires_at) * 1000)::bigint
                AS lease_expires_at_epoch_ms,
              attempt_count
`;
const formerDelete = `
  WITH abandoned AS MATERIALIZED (
    SELECT item_key
    FROM bpmn_platform.recovery_leases
    WHERE family = $1
      AND (
        (state = 'ready' AND next_attempt_at < now() - interval '1 day')
        OR (state = 'leased' AND lease_expires_at < now() - interval '1 day')
      )
      AND item_key <> ALL($2::bytea[])
    LIMIT 1000
    FOR UPDATE SKIP LOCKED
  )
  DELETE FROM bpmn_platform.recovery_leases AS lease
  USING abandoned
  WHERE lease.family = $1 AND lease.item_key = abandoned.item_key
`;

if (baseUrl === undefined || part === undefined) {
  test("the probe needs a database and a part", { skip: "not a measurement" });
} else {
  const { runtime, create, migrate, drop } = snapshotDatabase(baseUrl, "probe-claims");
  const say = (line: string) => { process.stdout.write(`PROBE ${part} ${line}\n`); };
  const family = "probe";
  const workerId = Uint8Array.of(1);
  const leaseDurationMs = 30_000;
  before(async () => { await create(); await migrate(); });
  after(async () => { await drop(); });

  let statements = 0;
  let keysSent = 0;
  const count = (query: PostgresqlQuery) => {
    statements += 1;
    for (const value of query.values ?? []) if (Array.isArray(value)) keysSent += value.length;
  };
  /** Counts BEGIN and COMMIT as statements too, since each is a round trip. */
  const counted = {
    query: async (query: PostgresqlQuery) => { count(query); return await runtime.query(query); },
    transaction: async <Result>(run: (session: PostgresqlSession) => Promise<Result>) => {
      statements += 2;
      return await runtime.transaction(async (session) => await run({ query: async (query: PostgresqlQuery) => { count(query); return await session.query(query); } } as PostgresqlSession));
    },
  } as unknown as PostgresqlRuntime;

  type Claims = () => Promise<RecoveryLease | null>;
  const former = async (keys: readonly Uint8Array[]): Promise<Claims> => {
    let waiting = keys;
    return async () => await counted.transaction(async (session) => {
      const sent = waiting.map((key) => Buffer.from(key));
      await session.query({ text: formerInsert, values: [family, sent] });
      const [row] = (await session.query({ text: formerSelect, values: [family, sent, 1, [], false] })).rows;
      const itemKey = row?.item_key as Uint8Array | undefined;
      const leaseToken = randomUUID();
      if (itemKey !== undefined) {
        await session.query({ text: formerUpdate, values: [family, Buffer.from(itemKey), leaseToken, Buffer.from(workerId), leaseDurationMs] });
        const taken = Buffer.from(itemKey);
        waiting = waiting.filter((key) => !taken.equals(key));
      }
      await session.query({ text: formerDelete, values: [family, sent] });
      return itemKey === undefined ? null : { family, itemKey: Uint8Array.from(itemKey), leaseToken, workerId, leaseExpiresAtEpochMs: 1, attempt: 1 };
    });
  };
  const built = async (keys: readonly Uint8Array[]): Promise<Claims> => {
    const queue = await RecoveryQueue.open(new PostgresqlRecoveryLeaseStore(counted), { family, workerId, leaseDurationMs, createLeaseToken: randomUUID }, { keys });
    return async () => (await queue.claim(false))?.lease ?? null;
  };

  const store = new PostgresqlRecoveryLeaseStore(runtime);
  const round = async (name: string, open: (keys: readonly Uint8Array[]) => Promise<Claims>, items: number, batch: number) => {
    await runtime.query({ text: "TRUNCATE bpmn_platform.recovery_leases" });
    const keys = Array.from({ length: items }, () => new TextEncoder().encode(JSON.stringify(randomUUID())));
    [statements, keysSent] = [0, 0];
    let [claiming, completing, longest] = [0, 0, 0];
    const seen = new Set<string>();
    const timed = async <Result>(work: () => Promise<Result>): Promise<Result> => {
      const from = performance.now();
      try { return await work(); } finally { const took = performance.now() - from; claiming += took; longest = Math.max(longest, took); }
    };
    for (let done = 0; done < items; done += batch) {
      const next = await timed(async () => await open(keys));
      for (let item = 0; item < batch; item += 1) {
        const lease = await timed(next);
        assert.ok(lease);
        seen.add(Buffer.from(lease.itemKey).toString("hex"));
        const from = performance.now();
        await store.complete(lease, async () => undefined);
        completing += performance.now() - from;
      }
    }
    assert.equal(seen.size, items, "a round takes each item once");
    say(`${name} items=${items} batch=${batch} claims=${claiming.toFixed(0)}ms perItem=${(claiming / items).toFixed(2)}ms longest=${longest.toFixed(1)}ms statementsPerItem=${(statements / items).toFixed(2)} keysSentPerItem=${(keysSent / items).toFixed(1)} completes=${completing.toFixed(0)}ms`);
  };

  test("the claims of a round", async () => {
    // Connections and plans are warm before anything counts.
    await round("(warming up)", former, 20, 20);
    await round("(warming up)", built, 20, 20);
    const items = Number(size);
    const batches = each === undefined ? [...new Set([100, items])] : [Number(each)];
    for (const batch of batches) {
      if (which !== "built") await round("former", former, items, batch);
      if (which !== "former") for (let time = 0; time < 3; time += 1) await round("built", built, items, batch);
    }
  });
}
