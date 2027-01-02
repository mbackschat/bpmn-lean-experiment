import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";

import {
  readRecoveryWorkerConfig,
  snapshotRecoveryWorkerConfig,
} from "../dist/config.js";

const required = {
  PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://runtime:secret@127.0.0.1/platform",
  PLATFORM_RECOVERY_WORKER_ID: "worker-a",
  PLATFORM_PROJECTION_REFRESH_AFTER_MS: "5000",
  PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({
    profiles: { standard: [] },
    servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
  }),
};

test("requires the runtime credential, worker identity, and projection refresh age without migration fallback", () => {
  assert.throws(
    () => readRecoveryWorkerConfig({
      PLATFORM_POSTGRESQL_MIGRATION_URL: required.PLATFORM_POSTGRESQL_RUNTIME_URL,
      PLATFORM_RECOVERY_WORKER_ID: required.PLATFORM_RECOVERY_WORKER_ID,
      PLATFORM_PROJECTION_REFRESH_AFTER_MS:
        required.PLATFORM_PROJECTION_REFRESH_AFTER_MS,
    }),
    /PLATFORM_POSTGRESQL_RUNTIME_URL/u,
  );
  assert.throws(
    () => readRecoveryWorkerConfig({
      PLATFORM_POSTGRESQL_RUNTIME_URL: required.PLATFORM_POSTGRESQL_RUNTIME_URL,
      PLATFORM_RECOVERY_WORKER_ID: required.PLATFORM_RECOVERY_WORKER_ID,
      PLATFORM_PROJECTION_MAX_AGE_MS: "3000",
    }),
    /PLATFORM_PROJECTION_REFRESH_AFTER_MS/u,
  );
  assert.throws(
    () => readRecoveryWorkerConfig({ ...required, PLATFORM_RECOVERY_WORKER_ID: "" }),
    /PLATFORM_RECOVERY_WORKER_ID/u,
  );
  assert.throws(
    () => readRecoveryWorkerConfig({ ...required, PLATFORM_RECOVERY_WORKER_ID: "   " }),
    /PLATFORM_RECOVERY_WORKER_ID/u,
  );
  assert.throws(
    () => readRecoveryWorkerConfig({ ...required, PLATFORM_POSTGRESQL_RUNTIME_URL: "not a url" }),
    (error: unknown) => error instanceof Error &&
      !error.message.includes("runtime:secret"),
  );
});

test("refuses a pause between two looks at the engine's list below five seconds, with the reason", () => {
  assert.throws(() => readRecoveryWorkerConfig({ ...required, PLATFORM_PROJECTION_REFRESH_AFTER_MS: "4999" }),
    /^RecoveryWorkerConfigurationError: PLATFORM_PROJECTION_REFRESH_AFTER_MS must be at least 5000: it is the pause between two looks at Temporal's whole list of running instances$/u);
});

test("requires the engine deployment the server reads too", () => {
  const { PLATFORM_ENGINE_DEPLOYMENT_JSON: _deployment, ...withoutDeployment } = required;
  assert.throws(() => readRecoveryWorkerConfig(withoutDeployment), /PLATFORM_ENGINE_DEPLOYMENT_JSON is required/u);
  assert.deepEqual(readRecoveryWorkerConfig(required).engineDeployment.profiles, { standard: [] });
});

test("uses bounded local defaults and snapshots the caller environment", () => {
  const environment = { ...required };
  const config = readRecoveryWorkerConfig(environment);
  environment.PLATFORM_RECOVERY_WORKER_ID = "changed";
  assert.equal(config.workerId, "worker-a");
  assert.equal(config.maxSourceBytes, 1_048_576);
  assert.equal(config.temporalAddress, "127.0.0.1:7233");
  assert.equal(config.temporalTls, null);
  assert.equal(config.postgresqlMaxConnections, 16);
  assert.equal(config.candidateLimit, 1_000);
  assert.equal(config.batchSize, 100);
  assert.equal(config.leaseDurationMs, 30_000);
  assert.equal(config.itemDeadlineMs, 10_000);
  assert.equal(config.retryDelayMs, 1_000);
  assert.equal(config.concurrencyPerFamily, 1);
  assert.deepEqual([config.readingsAtOnce, config.questionsAtMost], [4, 80]);
  assert.deepEqual([config.sendingsAtOnce, config.sendingQuestionsAtMost], [2, 40]);
  assert.equal(config.pollingDelayMs, 250);
  assert.equal(config.auditBatchSize, 100);
  assert.equal(config.maxWorkTasksPerProcess, 1_000);
  assert.equal(config.maxIncidentsPerProcess, 1_000);
  assert.equal(config.projectionRefreshAfterMs, 5_000);
});

test("an engine address needs a word on TLS, and the files of a secured connection are only named", () => {
  const address = { ...required, PLATFORM_TEMPORAL_ADDRESS: "temporal.internal:7233" };
  assert.throws(() => readRecoveryWorkerConfig(address), /^RecoveryWorkerConfigurationError: PLATFORM_TEMPORAL_TLS must be on or off, since PLATFORM_TEMPORAL_ADDRESS names a server$/u);
  assert.equal(readRecoveryWorkerConfig({ ...address, PLATFORM_TEMPORAL_TLS: "off" }).temporalTls, null);
  assert.deepEqual(snapshotRecoveryWorkerConfig(readRecoveryWorkerConfig({ ...address, PLATFORM_TEMPORAL_TLS: "on", PLATFORM_TEMPORAL_TLS_SERVER_NAME: "t" })).temporalTls, { serverName: "t" });
});

test("the readings have as many places as all families where those have more, and as many questions as the operator allows", () => {
  const limitsOf = (environment: NodeJS.ProcessEnv) => {
    const { readingsAtOnce, questionsAtMost } = readRecoveryWorkerConfig({ ...required, ...environment });
    return [readingsAtOnce, questionsAtMost];
  };
  assert.deepEqual(limitsOf({ PLATFORM_RECOVERY_CONCURRENCY_PER_FAMILY: "2" }), [4, 80]);
  assert.deepEqual(limitsOf({ PLATFORM_RECOVERY_CONCURRENCY_PER_FAMILY: "8" }), [8, 160]);
  assert.deepEqual(limitsOf({ PLATFORM_RECOVERY_CONCURRENCY_PER_FAMILY: "8", PLATFORM_RECOVERY_READINGS_AT_ONCE: "2" }), [2, 40]);
  assert.deepEqual(limitsOf({ PLATFORM_RECOVERY_QUESTIONS_AT_MOST: "4" }), [4, 4]);
  assert.throws(() => limitsOf({ PLATFORM_RECOVERY_QUESTIONS_AT_MOST: "3" }), /PLATFORM_RECOVERY_QUESTIONS_AT_MOST must be at least as high as PLATFORM_RECOVERY_READINGS_AT_ONCE/u);
});

test("actions and completions have two places each at least, as many as all families where those have more, and twenty questions for each place", () => {
  for (const [each, places, questions] of [["1", 2, 40], ["2", 2, 40], ["5", 5, 100]] as const) {
    const { sendingsAtOnce, sendingQuestionsAtMost } = readRecoveryWorkerConfig({ ...required, PLATFORM_RECOVERY_CONCURRENCY_PER_FAMILY: each });
    assert.deepEqual([sendingsAtOnce, sendingQuestionsAtMost], [places, questions]);
  }
});

test("rejects unsafe bounds and inconsistent batch and lease relationships", () => {
  for (const [name, value] of [
    ["PLATFORM_RECOVERY_CANDIDATE_LIMIT", "0"],
    ["PLATFORM_RECOVERY_BATCH_SIZE", "1.5"],
    ["PLATFORM_RECOVERY_LEASE_DURATION_MS", "9007199254740992"],
  ] as const) {
    assert.throws(() => readRecoveryWorkerConfig({ ...required, [name]: value }), /positive/u);
  }
  assert.throws(
    () => readRecoveryWorkerConfig({
      ...required,
      PLATFORM_RECOVERY_CANDIDATE_LIMIT: "10",
      PLATFORM_RECOVERY_BATCH_SIZE: "11",
    }),
    /PLATFORM_RECOVERY_CANDIDATE_LIMIT.*PLATFORM_RECOVERY_BATCH_SIZE/u,
  );
  assert.throws(
    () => readRecoveryWorkerConfig({
      ...required,
      PLATFORM_RECOVERY_LEASE_DURATION_MS: "10000",
      PLATFORM_RECOVERY_ITEM_DEADLINE_MS: "10000",
    }),
    /PLATFORM_RECOVERY_ITEM_DEADLINE_MS.*PLATFORM_RECOVERY_LEASE_DURATION_MS/u,
  );
});

test("validates programmatic configuration without retaining credential-bearing objects", () => {
  const config = readRecoveryWorkerConfig(required);
  const snapshot = snapshotRecoveryWorkerConfig(config);
  assert.notEqual(snapshot, config);
  assert.equal(snapshot.postgresqlRuntimeUrl, config.postgresqlRuntimeUrl);
  assert.throws(
    () => snapshotRecoveryWorkerConfig({ ...config, candidateLimit: 10, batchSize: 11 }),
    /PLATFORM_RECOVERY_CANDIDATE_LIMIT.*PLATFORM_RECOVERY_BATCH_SIZE/u,
  );
});

test("the evaluation set-up leaves the worker the time to end its attempts and to write what became of them", async () => {
  const [, service] = /^ {2}platform-recovery-worker:\n((?: {4}.*\n)+)/mu.exec(await readFile(new URL("../../../../compose.yaml", import.meta.url), "utf8"))!;
  const [, seconds] = /^ {4}stop_grace_period: (\d+)s$/mu.exec(service!) ?? [];
  const { itemDeadlineMs, postgresqlConnectionTimeoutMs, postgresqlQueryTimeoutMs } = readRecoveryWorkerConfig(required);
  const attemptMs = itemDeadlineMs;
  // The loop gives the question for the item's date as much time as an attempt.
  const pauseMs = itemDeadlineMs;
  const writeMs = postgresqlConnectionTimeoutMs + postgresqlQueryTimeoutMs;
  // The pool closes once the last statement of an abandoned attempt is over.
  const closeMs = postgresqlQueryTimeoutMs;
  assert.ok(Number(seconds) * 1_000 > attemptMs + pauseMs + writeMs + closeMs);
});
