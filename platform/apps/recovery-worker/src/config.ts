import {
  EngineDeploymentError,
  TemporalSettingsError,
  decodeEngineDeployment,
  readEngineDeploymentEnvironment,
  readTemporalTls,
  type EngineDeployment,
  type TemporalTls,
} from "@bpmn-lean/platform-engine-gateway";
import { mostPostgresqlConnections } from "@bpmn-lean/platform-postgresql-runtime";

/** A setting the recovery Worker cannot start with. Its message is shown to the operator as it is, so it names the setting and never quotes its value. */
export class RecoveryWorkerConfigurationError extends Error {
  override readonly name = "RecoveryWorkerConfigurationError";
}

const defaults = Object.freeze({
  maxSourceBytes: 1_048_576,
  temporalAddress: "127.0.0.1:7233",
  temporalNamespace: "default",
  temporalTaskQueue: "bpmn-semantic",
  temporalConnectTimeoutMs: 5_000,
  postgresqlMaxConnections: 16,
  postgresqlConnectionTimeoutMs: 5_000,
  postgresqlIdleTimeoutMs: 30_000,
  postgresqlQueryTimeoutMs: 5_000,
  postgresqlStatementTimeoutMs: 5_000,
  postgresqlLockTimeoutMs: 2_000,
  postgresqlIdleInTransactionTimeoutMs: 5_000,
  candidateLimit: 1_000,
  batchSize: 100,
  leaseDurationMs: 30_000,
  itemDeadlineMs: 10_000,
  retryDelayMs: 1_000,
  concurrencyPerFamily: 1,
  // For one recovery Worker beside one Worker of the engine: the Workflows of that one run in one thread, which eight questions at once
  // filled, two of them for each instance (hosted measurement, 2026-12-29). More would let every command wait longer.
  readingsAtOnce: 4,
  // With a single one the turns between the latest and the longest due are off, and a hundred silent ones would hold up the others for over a minute.
  fewestSendingsAtOnce: 2,
  // An item without an answer leaves its place after half a second and ends after 7.5 s, so 15 of them come from one place at most.
  questionsForEachPlace: 20,
  pollingDelayMs: 250,
  auditBatchSize: 100,
  maxWorkTasksPerProcess: 1_000,
  maxIncidentsPerProcess: 1_000,
});

const limits = Object.freeze({
  safe: Number.MAX_SAFE_INTEGER,
  durationMs: 86_400_000,
  connections: mostPostgresqlConnections,
  candidateLimit: 1_000,
  batchSize: 1_000,
  concurrency: 1_000,
  questions: 20_000,
  auditBatchSize: 1_000,
  projectionItems: 10_000,
  workerIdBytes: 1_024,
});

/** A look reads all running instances, 500 a page, so a shorter pause would only ask Temporal for what the last look just told. */
const shortestLookPauseMs = 5_000;

export type RecoveryWorkerConfig = Readonly<{
  postgresqlRuntimeUrl: string;
  workerId: string;
  /** Where the worker says which families fail (`FailingFamilies`), `null` for nowhere. */
  healthFile: string | null;
  /** The shortest pause between two looks at Temporal's list of running instances. */
  projectionRefreshAfterMs: number;
  maxSourceBytes: number;
  temporalAddress: string;
  /** `null` for a connection in the clear. */
  temporalTls: TemporalTls | null;
  temporalNamespace: string;
  temporalTaskQueue: string;
  temporalConnectTimeoutMs: number;
  /** Required: the profile catalog, served requirements and effect bound have no safe default. */
  engineDeployment: EngineDeployment;
  postgresqlMaxConnections: number;
  postgresqlConnectionTimeoutMs: number;
  postgresqlIdleTimeoutMs: number;
  postgresqlQueryTimeoutMs: number;
  postgresqlStatementTimeoutMs: number;
  postgresqlLockTimeoutMs: number;
  postgresqlIdleInTransactionTimeoutMs: number;
  candidateLimit: number;
  batchSize: number;
  leaseDurationMs: number;
  itemDeadlineMs: number;
  retryDelayMs: number;
  concurrencyPerFamily: number;
  /** How many instances this Worker reads at once, as long as the engine answers. */
  readingsAtOnce: number;
  /** The most questions about instances that this Worker has under way at the engine, those among them that get no answer. */
  questionsAtMost: number;
  /** How many actions of operators, and as many completions, this Worker sends at once, as long as the engine answers. */
  sendingsAtOnce: number;
  /** The same as `questionsAtMost` for the actions, and once more for the completions. */
  sendingQuestionsAtMost: number;
  pollingDelayMs: number;
  auditBatchSize: number;
  maxWorkTasksPerProcess: number;
  maxIncidentsPerProcess: number;
}>;

/**
 * Reads a credential-bearing environment once and returns an immutable value snapshot.
 * Projection refresh age is intentionally distinct from the API's accepted maximum age so
 * deployments can rebuild before readers reach their fail-closed freshness boundary.
 */
export function readRecoveryWorkerConfig(
  environment: NodeJS.ProcessEnv = process.env,
): RecoveryWorkerConfig {
  const concurrencyPerFamily = readInteger(environment, "PLATFORM_RECOVERY_CONCURRENCY_PER_FAMILY", defaults.concurrencyPerFamily, limits.concurrency);
  const readingsAtOnce = readInteger(environment, "PLATFORM_RECOVERY_READINGS_AT_ONCE", Math.max(concurrencyPerFamily, defaults.readingsAtOnce), limits.concurrency);
  const sendingsAtOnce = Math.max(concurrencyPerFamily, defaults.fewestSendingsAtOnce);
  const config: RecoveryWorkerConfig = {
    postgresqlRuntimeUrl: readRequired(environment, "PLATFORM_POSTGRESQL_RUNTIME_URL"),
    workerId: readRequired(environment, "PLATFORM_RECOVERY_WORKER_ID"),
    healthFile: environment.PLATFORM_RECOVERY_WORKER_HEALTH_FILE === undefined
      ? null : readRequired(environment, "PLATFORM_RECOVERY_WORKER_HEALTH_FILE"),
    projectionRefreshAfterMs: readInteger(
      environment,
      "PLATFORM_PROJECTION_REFRESH_AFTER_MS",
      undefined,
      limits.durationMs,
    ),
    maxSourceBytes: readInteger(
      environment,
      "PLATFORM_MAX_SOURCE_BYTES",
      defaults.maxSourceBytes,
      limits.safe,
    ),
    temporalAddress: readOptional(
      environment,
      "PLATFORM_TEMPORAL_ADDRESS",
      defaults.temporalAddress,
    ),
    temporalTls: inOwnWords(() => readTemporalTls(environment, "PLATFORM_TEMPORAL_")),
    temporalNamespace: readOptional(
      environment,
      "PLATFORM_TEMPORAL_NAMESPACE",
      defaults.temporalNamespace,
    ),
    temporalTaskQueue: readOptional(
      environment,
      "PLATFORM_TEMPORAL_TASK_QUEUE",
      defaults.temporalTaskQueue,
    ),
    temporalConnectTimeoutMs: readInteger(
      environment,
      "PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS",
      defaults.temporalConnectTimeoutMs,
      limits.durationMs,
    ),
    postgresqlMaxConnections: readInteger(
      environment,
      "PLATFORM_POSTGRESQL_MAX_CONNECTIONS",
      defaults.postgresqlMaxConnections,
      limits.connections,
    ),
    postgresqlConnectionTimeoutMs: readInteger(
      environment,
      "PLATFORM_POSTGRESQL_CONNECTION_TIMEOUT_MS",
      defaults.postgresqlConnectionTimeoutMs,
      limits.durationMs,
    ),
    postgresqlIdleTimeoutMs: readInteger(
      environment,
      "PLATFORM_POSTGRESQL_IDLE_TIMEOUT_MS",
      defaults.postgresqlIdleTimeoutMs,
      limits.durationMs,
    ),
    postgresqlQueryTimeoutMs: readInteger(
      environment,
      "PLATFORM_POSTGRESQL_QUERY_TIMEOUT_MS",
      defaults.postgresqlQueryTimeoutMs,
      limits.durationMs,
    ),
    postgresqlStatementTimeoutMs: readInteger(
      environment,
      "PLATFORM_POSTGRESQL_STATEMENT_TIMEOUT_MS",
      defaults.postgresqlStatementTimeoutMs,
      limits.durationMs,
    ),
    postgresqlLockTimeoutMs: readInteger(
      environment,
      "PLATFORM_POSTGRESQL_LOCK_TIMEOUT_MS",
      defaults.postgresqlLockTimeoutMs,
      limits.durationMs,
    ),
    postgresqlIdleInTransactionTimeoutMs: readInteger(
      environment,
      "PLATFORM_POSTGRESQL_IDLE_IN_TRANSACTION_TIMEOUT_MS",
      defaults.postgresqlIdleInTransactionTimeoutMs,
      limits.durationMs,
    ),
    candidateLimit: readInteger(
      environment,
      "PLATFORM_RECOVERY_CANDIDATE_LIMIT",
      defaults.candidateLimit,
      limits.candidateLimit,
    ),
    batchSize: readInteger(
      environment,
      "PLATFORM_RECOVERY_BATCH_SIZE",
      defaults.batchSize,
      limits.batchSize,
    ),
    leaseDurationMs: readInteger(
      environment,
      "PLATFORM_RECOVERY_LEASE_DURATION_MS",
      defaults.leaseDurationMs,
      limits.durationMs,
    ),
    itemDeadlineMs: readInteger(
      environment,
      "PLATFORM_RECOVERY_ITEM_DEADLINE_MS",
      defaults.itemDeadlineMs,
      limits.durationMs,
    ),
    retryDelayMs: readInteger(
      environment,
      "PLATFORM_RECOVERY_RETRY_DELAY_MS",
      defaults.retryDelayMs,
      limits.durationMs,
    ),
    concurrencyPerFamily,
    readingsAtOnce,
    questionsAtMost: readInteger(environment, "PLATFORM_RECOVERY_QUESTIONS_AT_MOST", readingsAtOnce * defaults.questionsForEachPlace, limits.questions),
    sendingsAtOnce,
    sendingQuestionsAtMost: sendingsAtOnce * defaults.questionsForEachPlace,
    pollingDelayMs: readInteger(
      environment,
      "PLATFORM_RECOVERY_POLLING_DELAY_MS",
      defaults.pollingDelayMs,
      limits.durationMs,
    ),
    auditBatchSize: readInteger(
      environment,
      "PLATFORM_RECOVERY_AUDIT_BATCH_SIZE",
      defaults.auditBatchSize,
      limits.auditBatchSize,
    ),
    maxWorkTasksPerProcess: readInteger(
      environment,
      "PLATFORM_RECOVERY_MAX_WORK_TASKS_PER_PROCESS",
      defaults.maxWorkTasksPerProcess,
      limits.projectionItems,
    ),
    maxIncidentsPerProcess: readInteger(
      environment,
      "PLATFORM_RECOVERY_MAX_INCIDENTS_PER_PROCESS",
      defaults.maxIncidentsPerProcess,
      limits.projectionItems,
    ),
    // Read last, so a malformed ordinary setting is reported before a missing deployment.
    engineDeployment: inOwnWords(() => readEngineDeploymentEnvironment(environment)),
  };
  return snapshotRecoveryWorkerConfig(config);
}

/** Revalidates programmatic input before creating either credential-owning runtime. */
export function snapshotRecoveryWorkerConfig(
  value: RecoveryWorkerConfig,
): RecoveryWorkerConfig {
  requirePostgresqlUrl(value.postgresqlRuntimeUrl);
  requireText(value.workerId, "PLATFORM_RECOVERY_WORKER_ID");
  if (new TextEncoder().encode(value.workerId).byteLength > limits.workerIdBytes) {
    throw new RecoveryWorkerConfigurationError("PLATFORM_RECOVERY_WORKER_ID exceeds 1024 UTF-8 bytes");
  }
  for (const [name, maximum] of [
    ["projectionRefreshAfterMs", limits.durationMs],
    ["maxSourceBytes", limits.safe],
    ["temporalConnectTimeoutMs", limits.durationMs],
    ["postgresqlMaxConnections", limits.connections],
    ["postgresqlConnectionTimeoutMs", limits.durationMs],
    ["postgresqlIdleTimeoutMs", limits.durationMs],
    ["postgresqlQueryTimeoutMs", limits.durationMs],
    ["postgresqlStatementTimeoutMs", limits.durationMs],
    ["postgresqlLockTimeoutMs", limits.durationMs],
    ["postgresqlIdleInTransactionTimeoutMs", limits.durationMs],
    ["candidateLimit", limits.candidateLimit],
    ["batchSize", limits.batchSize],
    ["leaseDurationMs", limits.durationMs],
    ["itemDeadlineMs", limits.durationMs],
    ["retryDelayMs", limits.durationMs],
    ["concurrencyPerFamily", limits.concurrency],
    ["readingsAtOnce", limits.concurrency],
    ["questionsAtMost", limits.questions],
    ["sendingsAtOnce", limits.concurrency],
    ["sendingQuestionsAtMost", limits.questions],
    ["pollingDelayMs", limits.durationMs],
    ["auditBatchSize", limits.auditBatchSize],
    ["maxWorkTasksPerProcess", limits.projectionItems],
    ["maxIncidentsPerProcess", limits.projectionItems],
  ] as const) {
    requireInteger(value[name], name, maximum);
  }
  if (value.projectionRefreshAfterMs < shortestLookPauseMs) {
    throw new RecoveryWorkerConfigurationError(`PLATFORM_PROJECTION_REFRESH_AFTER_MS must be at least ${String(shortestLookPauseMs)}: it is the pause between two looks at Temporal's whole list of running instances`);
  }
  requireText(value.temporalAddress, "PLATFORM_TEMPORAL_ADDRESS");
  requireText(value.temporalNamespace, "PLATFORM_TEMPORAL_NAMESPACE");
  requireText(value.temporalTaskQueue, "PLATFORM_TEMPORAL_TASK_QUEUE");
  if (value.candidateLimit < value.batchSize) {
    throw new RecoveryWorkerConfigurationError("PLATFORM_RECOVERY_CANDIDATE_LIMIT must be at least as high as PLATFORM_RECOVERY_BATCH_SIZE");
  }
  if (value.questionsAtMost < value.readingsAtOnce) {
    throw new RecoveryWorkerConfigurationError("PLATFORM_RECOVERY_QUESTIONS_AT_MOST must be at least as high as PLATFORM_RECOVERY_READINGS_AT_ONCE");
  }
  if (value.itemDeadlineMs >= value.leaseDurationMs) {
    throw new RecoveryWorkerConfigurationError("PLATFORM_RECOVERY_ITEM_DEADLINE_MS must be less than PLATFORM_RECOVERY_LEASE_DURATION_MS");
  }
  return Object.freeze({ ...value, temporalTls: structuredClone(value.temporalTls), engineDeployment: decodeEngineDeployment(structuredClone(value.engineDeployment)) });
}

/** What `read` answers. Both errors name the setting and quote no value, as an error of this file does. */
function inOwnWords<Value>(read: () => Value): Value {
  try {
    return read();
  } catch (error: unknown) {
    if (!(error instanceof EngineDeploymentError || error instanceof TemporalSettingsError)) throw error;
    throw new RecoveryWorkerConfigurationError(error.message, { cause: error });
  }
}

function readRequired(environment: NodeJS.ProcessEnv, name: string): string {
  const value = environment[name];
  if (value === undefined || value.length === 0) {
    throw new RecoveryWorkerConfigurationError(`${name} must be a nonempty string`);
  }
  return value;
}

function readOptional(
  environment: NodeJS.ProcessEnv,
  name: string,
  fallback: string,
): string {
  const value = environment[name] ?? fallback;
  if (value.length === 0) throw new RecoveryWorkerConfigurationError(`${name} must be a nonempty string`);
  return value;
}

function readInteger(
  environment: NodeJS.ProcessEnv,
  name: string,
  fallback: number | undefined,
  maximum: number,
): number {
  const encoded = environment[name];
  if (encoded === undefined) {
    if (fallback === undefined) throw new RecoveryWorkerConfigurationError(`${name} is required`);
    return fallback;
  }
  if (!/^[1-9][0-9]*$/u.test(encoded)) {
    throw new RecoveryWorkerConfigurationError(`${name} must be a positive safe integer`);
  }
  const value = Number(encoded);
  requireInteger(value, name, maximum);
  return value;
}

function requireInteger(value: number, name: string, maximum: number): void {
  if (!Number.isSafeInteger(value) || value < 1 || value > maximum) {
    throw new RecoveryWorkerConfigurationError(`${name} must be a positive safe integer at most ${maximum}`);
  }
}

function requireText(value: string, name: string): void {
  if (
    typeof value !== "string" ||
    value.trim().length === 0 ||
    !value.isWellFormed()
  ) {
    throw new RecoveryWorkerConfigurationError(`${name} must be nonempty well-formed Unicode`);
  }
}

function requirePostgresqlUrl(value: string): void {
  let parsed: URL;
  try {
    parsed = new URL(value);
  } catch {
    throw new RecoveryWorkerConfigurationError("PLATFORM_POSTGRESQL_RUNTIME_URL must be a valid PostgreSQL URL");
  }
  if ((parsed.protocol !== "postgres:" && parsed.protocol !== "postgresql:") ||
      parsed.hostname.length === 0) {
    throw new RecoveryWorkerConfigurationError("PLATFORM_POSTGRESQL_RUNTIME_URL must be a valid PostgreSQL URL");
  }
}
