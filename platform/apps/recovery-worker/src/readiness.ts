import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { platformSchemaEpoch, sqlStateOf } from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  LeaseMutationResult,
  PostgresqlRecoveryLeaseStore,
  RecoveryQueue,
} from "@bpmn-lean/platform-recovery-runtime";
import type {
  RecoveryLeaseStore,
} from "@bpmn-lean/platform-recovery-runtime";

const readinessFamily = "recovery-worker.readiness";

type ReadinessRow = PostgresqlRow & Readonly<{
  server_major: unknown;
  epoch_rows: unknown;
  schema_epoch: unknown;
}>;

export type RecoveryWorkerReadinessOptions = Readonly<{
  runtime: PostgresqlRuntime;
  engineRuntime: Readonly<{ ensureConnected(): Promise<void> }>;
  workerId: Uint8Array;
  leaseDurationMs: number;
  createLeaseToken: () => string;
  createReadinessItemKey: () => Uint8Array;
  leaseStore?: RecoveryLeaseStore;
}>;

/**
 * Throws unless the database takes a lease: one that is full, only read or not granted answers a question and yet no family can
 * work with it. The lease is a row of its own, so that it waits for no other.
 */
async function requireLease(options: Omit<RecoveryWorkerReadinessOptions, "engineRuntime">): Promise<void> {
  const store = options.leaseStore ?? new PostgresqlRecoveryLeaseStore(options.runtime);
  const itemKey = snapshotNonemptyBytes(options.createReadinessItemKey());
  const queue = await RecoveryQueue.open(store, {
    family: readinessFamily,
    leaseDurationMs: options.leaseDurationMs,
    workerId: snapshotNonemptyBytes(options.workerId),
    createLeaseToken: options.createLeaseToken,
  }, [itemKey]);
  const lease = await queue.claim();
  if (lease === null) {
    throw new StoreContractError("recovery-worker readiness lease was not claimed");
  }
  const completed = await store.complete(lease, async () => undefined);
  if (completed !== LeaseMutationResult.Applied) {
    throw new StoreContractError("recovery-worker readiness lease was lost");
  }
}

/**
 * The readiness of the store for a worker that already works: it throws only where the store refuses, by PostgreSQL's word or by its
 * contract. One that is slow, cut or away is waited for, however long that lasts. An end would not help it, the failed
 * connections are thrown away, and each family's failure is told where it occurs.
 */
export async function confirmRecoveryWorkerStore(options: Omit<RecoveryWorkerReadinessOptions, "engineRuntime">): Promise<void> {
  try {
    await requireSchemaEpoch(options.runtime);
    await requireLease(options);
  } catch (error: unknown) {
    const errors: readonly unknown[] = error instanceof AggregateError ? error.errors : [error];
    if (errors.some(isRefusal)) throw error;
  }
}

/** Class 08 is a lost connection, 40 a lost race and 57 an operator's stop; the others are an idle transaction, no memory, no free connection and a wait for a lock. */
const passingStates = /^(?:08|40|57|25P03$|53200$|53300$|55P03$)/u;

function isRefusal(error: unknown): boolean {
  const state = sqlStateOf(error);
  return state === null ? error instanceof StoreContractError : !passingStates.test(state);
}

class StoreContractError extends Error {
  constructor(message: string, readonly diagnosis: FailureDiagnosis = FailureDiagnosis.SharedDatabaseSchema) {
    super(message);
  }
}

async function requireSchemaEpoch(runtime: Pick<PostgresqlRuntime, "query">): Promise<void> {
  const result = await runtime.query<ReadinessRow>({
    text: `
      SELECT
        current_setting('server_version_num')::integer / 10000 AS server_major,
        count(*)::integer AS epoch_rows,
        min(epoch)::integer AS schema_epoch
      FROM bpmn_platform_meta.schema_epoch
    `,
  });
  const row = exactlyOne(result.rows);
  if (decodeInteger(row.server_major) !== 18) {
    throw new StoreContractError("recovery-worker PostgreSQL readiness contract is not satisfied", FailureDiagnosis.SharedDatabaseVersion);
  }
  if (
    decodeInteger(row.epoch_rows) !== 1 ||
    decodeInteger(row.schema_epoch) !== platformSchemaEpoch
  ) {
    throw new StoreContractError("recovery-worker PostgreSQL readiness contract is not satisfied");
  }
}

/** Proves only bounded infrastructure health, and diagnoses what failed as the server does. It never discovers or counts domain work. */
export async function checkRecoveryWorkerReadiness(
  options: RecoveryWorkerReadinessOptions,
): Promise<void> {
  await requireSchemaEpoch(options.runtime).catch((cause: unknown): never => {
    throw new DiagnosedFailure(cause instanceof StoreContractError ? cause.diagnosis : FailureDiagnosis.SharedDatabaseUnanswered, { cause });
  });
  await requireLease(options);
  await options.engineRuntime.ensureConnected().catch((cause: unknown): never => {
    throw new DiagnosedFailure(FailureDiagnosis.EngineConnection, { cause });
  });
}

function exactlyOne(rows: readonly ReadinessRow[]): ReadinessRow {
  if (rows.length !== 1) {
    throw new StoreContractError("recovery-worker PostgreSQL readiness returned the wrong row count");
  }
  return rows[0]!;
}

function decodeInteger(value: unknown): number {
  const decoded = typeof value === "string" ? Number(value) : value;
  return Number.isSafeInteger(decoded) ? decoded as number : -1;
}

function snapshotNonemptyBytes(value: Uint8Array): Uint8Array {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError("recovery-worker readiness identity must be nonempty bytes");
  }
  return Uint8Array.from(value);
}
