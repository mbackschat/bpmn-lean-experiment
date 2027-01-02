import type {
  PostgresqlRow,
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import { leaseDueAtSql } from "./lease-due.js";
import {
  LeaseMutationResult,
  RecoveryLeaseIntegrityError,
} from "./recovery-contracts.js";
import type {
  ClaimFirstInput,
  EnqueueCandidatesInput,
  FailLeaseInput,
  RecoveryDatabaseApply,
  RecoveryLease,
  RecoveryLeaseStore,
  RetryLeaseInput,
  WaitingCandidate,
} from "./recovery-contracts.js";
import {
  snapshotCandidates,
  snapshotClaim,
  snapshotFailure,
  snapshotLease,
  snapshotRetry,
} from "./recovery-values.js";

type WaitingRow = PostgresqlRow & Readonly<{
  item_key: Uint8Array;
  attempt_count: string | number;
  due_in_ms: string | number;
}>;

type ClaimedRow = PostgresqlRow & Readonly<{
  item_key: Uint8Array;
  lease_expires_at_epoch_ms: string | number;
  attempt_count: string | number;
  left_behind: boolean;
}>;

type LockedLeaseRow = PostgresqlRow & Readonly<{
  state: string;
  lease_token: string | null;
}>;

/**
 * Deletes a family's rows that nobody has worked on for a day after they were due: an item decided elsewhere, as by its
 * user, is no candidate any more, so no claim would ever reach its row. An item that is a candidate after all gets a new
 * row and loses its count of attempts. The supplied candidates keep theirs, which are their places in the queue, and a
 * row another claim holds is left alone. The limit keeps the statement short after a long outage; `now()` is stable, so
 * the index bounds the search, which `clock_timestamp()` would not allow.
 */
const deleteAbandonedRows = `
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

/** PostgreSQL lease adapter over a caller-owned runtime. */
export class PostgresqlRecoveryLeaseStore implements RecoveryLeaseStore {
  readonly #runtime: PostgresqlRuntime;

  constructor(runtime: PostgresqlRuntime) {
    this.#runtime = runtime;
  }

  /**
   * The items due longest come first (`leaseDueAtSql`), items due alike in the supplied order. A completed item that is supplied again is due anew
   * from then, so it waits behind every item that a batch left out; in the supplied order alone the first items would take every
   * batch. One transaction adds the rows that are missing, reads the order and then deletes the family's abandoned rows, unless they are to be spared. It
   * deletes last: another Worker's insert may wait for a row deleted here, and this transaction must then wait for nothing itself.
   */
  async enqueueCandidates(input: EnqueueCandidatesInput): Promise<readonly WaitingCandidate[]> {
    const { family, candidateKeys, sparesAbandoned, longestWaitMs } = snapshotCandidates(input);
    if (candidateKeys.length === 0) return [];
    const keys = candidateKeys.map((key) => Buffer.from(key));
    return await this.#runtime.transaction(async (session) => {
      // In one order, so that two Workers which find the same new items never wait for each other in a circle; and all due at the same time, so
      // that this order does not replace the supplied one.
      await session.query({
        text: `
          INSERT INTO bpmn_platform.recovery_leases (
            family, item_key, state, next_attempt_at, attempt_count
          )
          SELECT $1, candidate.item_key, 'ready', statement_timestamp(), 0
          FROM unnest($2::bytea[]) AS candidate(item_key)
          ORDER BY candidate.item_key
          ON CONFLICT (family, item_key) DO NOTHING
        `,
        values: [family, keys],
      });
      const waiting = await session.query<WaitingRow>({
        text: `
          /* recovery:waiting-candidates */
          SELECT
            lease.item_key,
            lease.attempt_count,
            greatest(0, ceil(extract(epoch FROM due.at - clock_timestamp()) * 1000))::bigint
              AS due_in_ms
          FROM unnest($2::bytea[]) WITH ORDINALITY AS candidate(item_key, supplied_order)
          JOIN bpmn_platform.recovery_leases AS lease
            ON lease.family = $1 AND lease.item_key = candidate.item_key
          CROSS JOIN LATERAL (SELECT ${leaseDueAtSql("lease", "$3 * interval '1 millisecond'", "clock_timestamp()")} AS at) AS due
          WHERE lease.state <> 'failed'
          ORDER BY due.at, candidate.supplied_order
        `,
        values: [family, keys, longestWaitMs],
      });
      if (!sparesAbandoned) await session.query({ text: deleteAbandonedRows, values: [family, keys] });
      return waiting.rows.map((row) => ({
        itemKey: Uint8Array.from(decodeBytes(row.item_key, "item_key")),
        dueInMs: decodeSafeInteger(row.due_in_ms, "due_in_ms"),
        attempts: decodeSafeInteger(row.attempt_count, "attempt_count"),
      }));
    });
  }

  /**
   * One committed statement at `READ COMMITTED`. A row that another transaction holds is skipped and never waited for, since
   * whoever holds it takes or settles its item. The CTE is materialized because a plan that ran it again for each row of the
   * outer table would lease more than one item.
   */
  async claimFirst(input: ClaimFirstInput): Promise<RecoveryLease | null> {
    const { family, itemKeys, firstAttempt, leaseToken, workerId, leaseDurationMs, longestWaitMs } = snapshotClaim(input);
    const claimed = await this.#runtime.query<ClaimedRow>({
      text: `
        /* recovery:claim-first */
        WITH first AS MATERIALIZED (
          SELECT waiting.item_key, waiting.state = 'leased' AS left_behind
          FROM unnest($2::bytea[]) WITH ORDINALITY AS offered(item_key, place)
          JOIN bpmn_platform.recovery_leases AS waiting
            ON waiting.family = $1 AND waiting.item_key = offered.item_key
          WHERE (NOT $3::boolean OR waiting.attempt_count = 0)
            AND waiting.state <> 'failed'
            AND ${leaseDueAtSql("waiting", "$7 * interval '1 millisecond'", "clock_timestamp()")} <= clock_timestamp()
          ORDER BY offered.place
          LIMIT 1
          FOR UPDATE OF waiting SKIP LOCKED
        )
        UPDATE bpmn_platform.recovery_leases AS lease
        SET
          state = 'leased',
          lease_token = $4::uuid,
          worker_id = $5,
          lease_expires_at = clock_timestamp() + ($6 * interval '1 millisecond'),
          next_attempt_at = NULL,
          attempt_count = lease.attempt_count + 1,
          failure_code = NULL,
          failure_evidence = NULL
        FROM first
        WHERE lease.family = $1 AND lease.item_key = first.item_key
        RETURNING
          lease.item_key,
          floor(extract(epoch FROM lease.lease_expires_at) * 1000)::bigint
            AS lease_expires_at_epoch_ms,
          lease.attempt_count,
          first.left_behind
      `,
      values: [family, itemKeys.map((key) => Buffer.from(key)), firstAttempt, leaseToken, Buffer.from(workerId), leaseDurationMs, longestWaitMs],
    });
    if (claimed.rows.length === 0) return null;
    const row = exactlyOne(claimed.rows, "claim");
    return {
      family,
      itemKey: Uint8Array.from(decodeBytes(row.item_key, "item_key")),
      leaseToken,
      workerId,
      leaseExpiresAtEpochMs: decodeSafeInteger(row.lease_expires_at_epoch_ms, "lease_expires_at_epoch_ms"),
      attempt: decodePositiveSafeInteger(row.attempt_count, "attempt_count"),
      ...(row.left_behind === true ? { leftBehind: true } : {}),
    };
  }

  /** Applies database-only domain work while retaining the exact current lease unchanged. */
  async applyWhileOwned(
    lease: RecoveryLease,
    apply: RecoveryDatabaseApply,
  ): Promise<LeaseMutationResult> {
    const snapshot = snapshotLease(lease);
    validateApply(apply, "intermediate");
    return await this.#runtime.transaction(async (session) => {
      if (!(await ownsLease(session, snapshot))) {
        return LeaseMutationResult.LeaseLost;
      }
      await apply(session);
      return LeaseMutationResult.Applied;
    });
  }

  /** Applies database-only domain work and removes the current lease atomically. */
  async complete(
    lease: RecoveryLease,
    apply: RecoveryDatabaseApply,
  ): Promise<LeaseMutationResult> {
    const snapshot = snapshotLease(lease);
    validateApply(apply, "completion");
    return await this.#runtime.transaction(async (session) => {
      if (!(await ownsLease(session, snapshot))) {
        return LeaseMutationResult.LeaseLost;
      }
      await apply(session);
      const deleted = await session.query({
        text: `
          DELETE FROM bpmn_platform.recovery_leases
          WHERE family = $1 AND item_key = $2 AND state = 'leased'
            AND lease_token = $3::uuid
        `,
        values: [snapshot.family, Buffer.from(snapshot.itemKey), snapshot.leaseToken],
      });
      if (deleted.rowCount !== 1) {
        throw new RecoveryLeaseIntegrityError(
          "current recovery lease disappeared during completion",
        );
      }
      return LeaseMutationResult.Applied;
    });
  }

  /** Applies the item's domain work, if any, and makes its lease eligible after a database-clock delay, atomically. */
  async retry(
    lease: RecoveryLease,
    input: RetryLeaseInput,
  ): Promise<LeaseMutationResult> {
    const snapshot = snapshotLease(lease);
    const retry = snapshotRetry(input);
    return await this.#runtime.transaction(async (session) => {
      if (!(await ownsLease(session, snapshot))) {
        return LeaseMutationResult.LeaseLost;
      }
      await retry.apply?.(session);
      const updated = await session.query({
        text: `
          UPDATE bpmn_platform.recovery_leases
          SET
            state = 'ready',
            lease_token = NULL,
            worker_id = NULL,
            lease_expires_at = NULL,
            next_attempt_at = clock_timestamp() + ($4 * interval '1 millisecond'),
            failure_code = NULL,
            failure_evidence = NULL
          WHERE family = $1 AND item_key = $2 AND lease_token = $3::uuid
        `,
        values: [
          snapshot.family,
          Buffer.from(snapshot.itemKey),
          snapshot.leaseToken,
          retry.retryDelayMs,
        ],
      });
      requireOneMutation(updated.rowCount, "retry");
      return LeaseMutationResult.Applied;
    });
  }

  /** Retains the current item as permanently failed with bounded exact evidence. */
  async fail(
    lease: RecoveryLease,
    input: FailLeaseInput,
  ): Promise<LeaseMutationResult> {
    const snapshot = snapshotLease(lease);
    const failure = snapshotFailure(input);
    return await this.#runtime.transaction(async (session) => {
      if (!(await ownsLease(session, snapshot))) {
        return LeaseMutationResult.LeaseLost;
      }
      const updated = await session.query({
        text: `
          UPDATE bpmn_platform.recovery_leases
          SET
            state = 'failed',
            lease_token = NULL,
            worker_id = NULL,
            lease_expires_at = NULL,
            next_attempt_at = NULL,
            failure_code = $4,
            failure_evidence = $5
          WHERE family = $1 AND item_key = $2 AND lease_token = $3::uuid
        `,
        values: [
          snapshot.family,
          Buffer.from(snapshot.itemKey),
          snapshot.leaseToken,
          failure.failureCode,
          Buffer.from(failure.failureEvidence),
        ],
      });
      requireOneMutation(updated.rowCount, "fail");
      return LeaseMutationResult.Applied;
    });
  }
}

function validateApply(
  apply: RecoveryDatabaseApply,
  operation: "intermediate" | "completion",
): void {
  if (typeof apply !== "function") {
    throw new TypeError(`recovery ${operation} apply must be a function`);
  }
}

async function ownsLease(
  session: PostgresqlSession,
  lease: RecoveryLease,
): Promise<boolean> {
  const result = await session.query<LockedLeaseRow>({
    text: `
      SELECT state, lease_token
      FROM bpmn_platform.recovery_leases
      WHERE family = $1 AND item_key = $2
      FOR UPDATE
    `,
    values: [lease.family, Buffer.from(lease.itemKey)],
  });
  if (result.rows.length === 0) {
    return false;
  }
  const row = exactlyOne(result.rows, "lease ownership read");
  return row.state === "leased" && row.lease_token === lease.leaseToken;
}

function exactlyOne<Row>(rows: readonly Row[], operation: string): Row {
  const row = rows[0];
  if (rows.length !== 1 || row === undefined) {
    throw new RecoveryLeaseIntegrityError(`${operation} did not return exactly one row`);
  }
  return row;
}

function requireOneMutation(rowCount: number | null, operation: string): void {
  if (rowCount !== 1) {
    throw new RecoveryLeaseIntegrityError(
      `${operation} did not mutate exactly one current recovery lease`,
    );
  }
}

function decodeBytes(value: unknown, field: string): Uint8Array {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new RecoveryLeaseIntegrityError(`stored ${field} is not nonempty bytea`);
  }
  return Uint8Array.from(value);
}

function decodeSafeInteger(value: unknown, field: string): number {
  const decoded =
    typeof value === "string" && /^(?:0|[1-9][0-9]*)$/u.test(value)
      ? Number(value)
      : value;
  if (typeof decoded !== "number" || !Number.isSafeInteger(decoded) || decoded < 0) {
    throw new RecoveryLeaseIntegrityError(`stored ${field} is not a safe integer`);
  }
  return decoded;
}

function decodePositiveSafeInteger(value: unknown, field: string): number {
  const decoded = decodeSafeInteger(value, field);
  if (decoded < 1) {
    throw new RecoveryLeaseIntegrityError(`stored ${field} is not positive`);
  }
  return decoded;
}
