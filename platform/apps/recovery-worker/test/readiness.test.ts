import assert from "node:assert/strict";
import test from "node:test";

import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { LeaseMutationResult } from "@bpmn-lean/platform-recovery-runtime";
import type { ClaimFirstInput, EnqueueCandidatesInput } from "@bpmn-lean/platform-recovery-runtime";

import {
  checkRecoveryWorkerReadiness,
  confirmRecoveryWorkerStore,
} from "../dist/readiness.js";
import { reportRecoveryWorkerFailure } from "../dist/runtime.js";

test("proves version and exact epoch in one query, a disposable lease, and engine connectivity", async () => {
  const events: string[] = [];
  const runtime = {
    query: async ({ text }: { text: string }) => {
      events.push("query");
      assert.match(text, /server_version_num/u);
      assert.match(text, /schema_epoch/u);
      return {
        rows: [{ server_major: 18, epoch_rows: 1, schema_epoch: platformSchemaEpoch }],
        rowCount: 1,
      };
    },
  };
  const leaseStore = {
    enqueueCandidates: async ({ candidateKeys }: EnqueueCandidatesInput) => {
      events.push("enqueue");
      return candidateKeys.map((itemKey) => ({ itemKey, dueInMs: 0, attempts: 0 }));
    },
    claimFirst: async ({ family, itemKeys, leaseToken, workerId }: ClaimFirstInput) => {
      events.push("claim");
      assert.deepEqual([family, itemKeys], ["recovery-worker.readiness", [new TextEncoder().encode("unique")]]);
      return { family, itemKey: itemKeys[0]!, leaseToken, workerId, leaseExpiresAtEpochMs: Date.now() + 30_000, attempt: 1 };
    },
    complete: async (_lease: unknown, apply: (session: unknown) => Promise<void>) => {
      events.push("complete");
      await apply({});
      return LeaseMutationResult.Applied;
    },
  };
  await checkRecoveryWorkerReadiness({
    runtime: runtime as never,
    engineRuntime: { ensureConnected: async () => { events.push("engine"); } },
    leaseStore: leaseStore as never,
    workerId: new TextEncoder().encode("worker"),
    leaseDurationMs: 30_000,
    createLeaseToken: () => "00000000-0000-4000-8000-000000000001",
    createReadinessItemKey: () => new TextEncoder().encode("unique"),
  });
  assert.deepEqual(events, ["query", "enqueue", "claim", "complete", "engine"]);
});

test("fails readiness for the wrong major, row cardinality, epoch, or lease result", async () => {
  for (const [row, diagnosis] of [
    [{ server_major: 17, epoch_rows: 1, schema_epoch: platformSchemaEpoch }, FailureDiagnosis.SharedDatabaseVersion],
    [{ server_major: 18, epoch_rows: 2, schema_epoch: platformSchemaEpoch }, FailureDiagnosis.SharedDatabaseSchema],
    [{ server_major: 18, epoch_rows: 1, schema_epoch: 18 }, FailureDiagnosis.SharedDatabaseSchema],
    [{ server_major: 18, epoch_rows: 1, schema_epoch: 24 }, FailureDiagnosis.SharedDatabaseSchema],
  ] as const) {
    await assert.rejects(
      checkRecoveryWorkerReadiness(readinessFixture(row).options),
      (error) => error instanceof DiagnosedFailure && error.diagnosis === diagnosis,
    );
  }
  const fixture = readinessFixture({
    server_major: 18,
    epoch_rows: 1,
    schema_epoch: platformSchemaEpoch,
  }, LeaseMutationResult.LeaseLost);
  await assert.rejects(checkRecoveryWorkerReadiness(fixture.options), /readiness lease/u);
  assert.equal(fixture.engineCalls(), 0);
});

test("a store that PostgreSQL refuses is none to work with, and one that is slow, cut or away is one to wait for, though no start succeeds with it", async () => {
  const row = { server_major: 18, epoch_rows: 1, schema_epoch: platformSchemaEpoch };
  const coded = (code: string) => Object.assign(new Error(code), { code });
  await confirmRecoveryWorkerStore(readinessFixture(row).options);
  await assert.rejects(confirmRecoveryWorkerStore(readinessFixture({ ...row, schema_epoch: 45 }).options), /contract/u);
  const failing = (failure: Error) => {
    const { options } = readinessFixture(row);
    const fails = async () => { throw failure; };
    return [
      { ...options, runtime: { query: fails } as never },
      ...["enqueueCandidates", "claimFirst", "complete"].map((write) => ({ ...options, leaseStore: { ...options.leaseStore as object, [write]: fails } as never })),
    ];
  };
  const refusals = ["53100", "25006", "42501", "28P01", "3D000", "42P01"].map(coded);
  for (const refused of [...refusals, new AggregateError([coded("53100"), new Error("Query read timeout")], "both failed")]) {
    for (const options of failing(refused)) await assert.rejects(confirmRecoveryWorkerStore(options), (error) => error === refused, refused.message);
  }
  const passing = [
    ...["57014", "55P03", "25P03", "40P01", "57P01", "57P03", "53300", "08006", "ECONNREFUSED", "ECONNRESET", "EPIPE"].map(coded),
    new Error("Query read timeout"), new Error("timeout exceeded when trying to connect"), new Error("Connection terminated unexpectedly"),
  ];
  for (const slow of passing) {
    for (const options of failing(slow)) {
      await confirmRecoveryWorkerStore(options);
      await assert.rejects(checkRecoveryWorkerReadiness(options), (error) => error === slow || (error as Error).cause === slow, slow.message);
    }
  }
});

test("says which setting to look at where the database gives no answer, and shows nothing of the cause's text", async () => {
  const { options } = readinessFixture({ server_major: 18, epoch_rows: 1, schema_epoch: platformSchemaEpoch });
  const cause = new Error("SECRET-7f3a");
  const failure = await checkRecoveryWorkerReadiness({ ...options, runtime: { query: () => Promise.reject(cause) } as never })
    .then(() => assert.fail("it was ready"), (error: unknown) => error);
  assert.ok(failure instanceof DiagnosedFailure);
  assert.equal(failure.cause, cause);
  const lines: string[] = [];
  reportRecoveryWorkerFailure(failure, (line) => lines.push(line));
  assert.equal(lines.length, 1);
  assert.match(lines[0]!, /PLATFORM_POSTGRESQL_RUNTIME_URL/u);
  assert.equal(lines[0]!.includes("SECRET"), false, lines[0]);
});

test("says that the engine refused the connection and which settings to look at, and shows nothing of the cause's text", async () => {
  const { options } = readinessFixture({ server_major: 18, epoch_rows: 1, schema_epoch: platformSchemaEpoch });
  const cause = new Error("SECRET-7f3a");
  const failure = await checkRecoveryWorkerReadiness({ ...options, engineRuntime: { ensureConnected: () => Promise.reject(cause) } })
    .then(() => assert.fail("it was ready"), (error: unknown) => error);
  assert.ok(failure instanceof DiagnosedFailure);
  assert.equal(failure.diagnosis, FailureDiagnosis.EngineConnection);
  assert.equal(failure.cause, cause);
  const lines: string[] = [];
  reportRecoveryWorkerFailure(failure, (line) => lines.push(line));
  assert.equal(lines.length, 1);
  assert.equal(lines[0]!.includes(FailureDiagnosis.EngineConnection), true, lines[0]);
  assert.equal(lines[0]!.includes("SECRET"), false, lines[0]);
});

function readinessFixture(
  row: Record<string, number>,
  mutation = LeaseMutationResult.Applied,
) {
  let calls = 0;
  return {
    engineCalls: () => calls,
    options: {
      runtime: { query: async () => ({ rows: [row], rowCount: 1 }) } as never,
      engineRuntime: { ensureConnected: async () => { calls += 1; } },
      leaseStore: {
        enqueueCandidates: async ({ candidateKeys }: EnqueueCandidatesInput) => candidateKeys.map((itemKey) => ({ itemKey, dueInMs: 0, attempts: 0 })),
        claimFirst: async ({ family, itemKeys, leaseToken, workerId }: ClaimFirstInput) =>
          ({ family, itemKey: itemKeys[0]!, leaseToken, workerId, leaseExpiresAtEpochMs: Date.now() + 30_000, attempt: 1 }),
        complete: async () => mutation,
      } as never,
      workerId: new TextEncoder().encode("worker"),
      leaseDurationMs: 30_000,
      createLeaseToken: () => "00000000-0000-4000-8000-000000000001",
      createReadinessItemKey: () => new TextEncoder().encode("unique"),
    },
  };
}
