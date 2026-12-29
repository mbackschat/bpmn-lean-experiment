import assert from "node:assert/strict";
import test from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { LeaseMutationResult } from "@bpmn-lean/platform-recovery-runtime";
import type { ClaimFirstInput, EnqueueCandidatesInput } from "@bpmn-lean/platform-recovery-runtime";

import {
  checkRecoveryWorkerReadiness,
  requireRecoveryWorkerStore,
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
        rows: [{ server_major: 18, epoch_rows: 1, schema_epoch: 44 }],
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
  for (const row of [
    { server_major: 17, epoch_rows: 1, schema_epoch: 44 },
    { server_major: 18, epoch_rows: 2, schema_epoch: 44 },
    { server_major: 18, epoch_rows: 1, schema_epoch: 18 },
    { server_major: 18, epoch_rows: 1, schema_epoch: 24 },
  ]) {
    await assert.rejects(
      checkRecoveryWorkerReadiness(readinessFixture(row).options),
      /readiness/u,
    );
  }
  const fixture = readinessFixture({
    server_major: 18,
    epoch_rows: 1,
    schema_epoch: 44,
  }, LeaseMutationResult.LeaseLost);
  await assert.rejects(checkRecoveryWorkerReadiness(fixture.options), /readiness lease/u);
  assert.equal(fixture.engineCalls(), 0);
});

test("a store that answers but takes no write, or not of this worker, is none to work with", async () => {
  const row = { server_major: 18, epoch_rows: 1, schema_epoch: 44 };
  await requireRecoveryWorkerStore(readinessFixture(row).options);
  for (const code of ["53100", "25006", "42501"]) {
    const refused = Object.assign(new Error("refused"), { code });
    const { options } = readinessFixture(row);
    for (const write of ["enqueueCandidates", "claimFirst", "complete"]) {
      await assert.rejects(requireRecoveryWorkerStore({ ...options, leaseStore: { ...options.leaseStore, [write]: async () => { throw refused; } } as never }), (error) => error === refused);
    }
  }
});

test("says that the engine refused the connection and which settings to look at, and shows nothing of the cause's text", async () => {
  const { options } = readinessFixture({ server_major: 18, epoch_rows: 1, schema_epoch: 44 });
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
