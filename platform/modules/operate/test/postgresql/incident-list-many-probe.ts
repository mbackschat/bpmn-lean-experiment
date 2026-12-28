/**
 * Measures how long a round of the shared incident list takes beside many open instances, what each reading costs the
 * platform itself, and what one read of the finished list costs. The engine is a stand-in that answers after a stated delay.
 * Every result is one line that begins with `INCIDENT-LIST-MANY`; it ends by itself after `limitMs`.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { setTimeout as wait } from "node:timers/promises";

import {
  OperatePostgresqlRecoveryFamily,
  PostgresqlIncidentSnapshotReader,
  PostgresqlIncidentSnapshotRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlOperateRecoveryStepKind,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlIncidentSnapshotRecoveryStepOptions } from "@bpmn-lean/platform-operate";
import { PostgresqlRecoveryLeaseStore, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryLeaseStore } from "@bpmn-lean/platform-recovery-runtime";

import { processPublication } from "../support/process-instance-repository-contract.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";

const limitMs = 400_000;
const longestRoundMs = 150_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
if (baseUrl === undefined) throw new TypeError("BPMN_TEST_POSTGRES_URL is required");

/** `answerMs`: 6 for three questions to an engine Worker that has the instance in memory, 47 when it has to replay it first. */
type Case = Readonly<{
  open: number; lanes: number; workers: number; answerMs: number; batchSize: number; candidateLimit: number; incidentInEvery: number;
}>;
const usual = { workers: 1, answerMs: 6, batchSize: 100, candidateLimit: 1_000, incidentInEvery: 10 } as const;
const cases: readonly Case[] = [
  { ...usual, open: 1_000, lanes: 1 },
  { ...usual, open: 1_000, lanes: 16 },
  { ...usual, open: 3_000, lanes: 16 },
  { ...usual, open: 3_000, lanes: 16, answerMs: 47 },
  { ...usual, open: 3_000, lanes: 16, batchSize: 1_000 },
  { ...usual, open: 3_000, lanes: 16, candidateLimit: 100 },
  { ...usual, open: 3_000, lanes: 16, workers: 2 },
  { ...usual, open: 3_000, lanes: 16, incidentInEvery: 1 },
  { ...usual, open: 3_000, lanes: 1 },
];

const connections = 16;
const runtime = createOperateTestRuntime(baseUrl, "incident-list-many", connections);
const instances = new PostgresqlProcessInstanceRepository(runtime);
const family = OperatePostgresqlRecoveryFamily.IncidentSnapshot;
const report = (value: unknown) => { process.stdout.write(`INCIDENT-LIST-MANY ${JSON.stringify(value)}\n`); };

/** The times of one kind of work, in the order they ended. */
function timer() {
  const times: number[] = [];
  return {
    of: async <Result>(work: () => Promise<Result>): Promise<Result> => {
      const from = performance.now();
      try { return await work(); } finally { times.push(performance.now() - from); }
    },
    summary: () => {
      const sorted = times.toSorted((left, right) => left - right);
      const at = (share: number) => Number((sorted[Math.floor((sorted.length - 1) * share)] ?? 0).toFixed(2));
      return { count: sorted.length, medianMs: at(0.5), p95Ms: at(0.95), allMs: Math.round(sorted.reduce((sum, value) => sum + value, 0)) };
    },
  };
}

let started = 0;
async function startUntil(open: number): Promise<void> {
  await Promise.all(Array.from({ length: 8 }, async () => {
    while (started < open) {
      started += 1;
      await instances.recordConfirmed(processPublication(`instance-${String(started).padStart(5, "0")}`));
    }
  }));
  await runtime.query({ text: "ANALYZE" });
}

async function completedRound(): Promise<number> {
  const { rows } = await runtime.query({
    text: "SELECT coalesce(completed_generation, 0)::int AS generation FROM bpmn_platform.operate_incident_snapshot_control",
  });
  return Number(rows[0]?.generation);
}

function engine({ answerMs, incidentInEvery }: Case): PostgresqlIncidentSnapshotRecoveryStepOptions["gateway"] {
  return {
    observeIncidents: async ({ hostingProcessInstanceId: id }) => {
      await wait(answerMs);
      return {
        status: "observed", heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
        incidents: Number(id.slice(-5)) % incidentInEvery === 0 ? [failedEffect(id)] : [],
      };
    },
  };
}

async function measureRound(measured: Case): Promise<void> {
  await startUntil(measured.open);
  await runtime.query({ text: "TRUNCATE bpmn_platform.recovery_leases" });
  const times = { list: timer(), claim: timer(), prepare: timer(), write: timer() };
  const failures: unknown[] = [];
  const stopping = new AbortController();
  const before = await completedRound();
  // The round before is older than a millisecond, and no second one is due while this one is measured.
  await wait(5);
  const from = performance.now();
  const runtimes = Array.from({ length: measured.workers }, (_, index) =>
    createOperateTestRuntime(baseUrl!, `incident-list-many-worker-${String(index)}`, connections));
  const loops = runtimes.map(async (own, index) => {
    const stored = new PostgresqlRecoveryLeaseStore(own);
    const store: RecoveryLeaseStore = {
      claimCandidates: async (input) => await times.claim.of(async () => await stored.claimCandidates(input)),
      applyWhileOwned: async (lease, apply) => await stored.applyWhileOwned(lease, apply),
      complete: async (lease, apply) => await times.write.of(async () => await stored.complete(lease, apply)),
      retry: async (lease, input) => await stored.retry(lease, input),
      fail: async (lease, input) => await stored.fail(lease, input),
    };
    const source = new PostgresqlOperateRecoveryCandidateSource(own);
    const step = new PostgresqlIncidentSnapshotRecoveryStep({ runtime: own, gateway: engine(measured), maxIncidentsPerProcess: 1_000 });
    let refreshAfterMs = 1;
    await new RecoveryLoop(store, {
      family, workerId: Uint8Array.of(index + 1), batchSize: measured.batchSize, leaseDurationMs: 30_000, itemDeadlineMs: 10_000,
      retryDelayMs: 1_000, concurrency: measured.lanes, pollingDelayMs: 250, createLeaseToken: randomUUID,
      listCandidateKeys: async () => {
        const keys = await times.list.of(async () => await source.listCandidateKeys(family, measured.candidateLimit, refreshAfterMs));
        refreshAfterMs = 86_400_000;
        return keys;
      },
      handle: async (lease, context) => {
        const result = await times.prepare.of(async () => await step.prepare(lease.itemKey, context));
        if (result.kind !== PostgresqlOperateRecoveryStepKind.Complete) return assert.fail(`the reading ended with ${result.kind}`);
        return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
      },
      reportFailure: (error) => { failures.push(error); },
    }).runUntilAborted(stopping.signal, () => undefined);
  });
  const over = () => performance.now() - from > longestRoundMs;
  let complete = false;
  try {
    while (!(complete = await completedRound() > before) && !over()) await wait(20);
    const roundMs = Math.round(performance.now() - from);
    const { rows } = await runtime.query({
      text: `
        SELECT count(*)::int AS read, extract(epoch FROM max(item.observed_at) - min(item.observed_at)) * 1000 AS span
        FROM bpmn_platform.operate_incident_snapshot_generation_items AS item
        WHERE item.observed_at IS NOT NULL AND item.generation = (SELECT max(generation) FROM bpmn_platform.operate_incident_snapshot_generations)
      `,
    });
    report({
      kind: "round", ...measured, complete, roundMs, read: rows[0]?.read, firstToLastReadingMs: Math.round(Number(rows[0]?.span)),
      readingsPerSecond: Math.round(Number(rows[0]?.read) / roundMs * 1_000), failures: failures.map(String).slice(0, 3),
      ...Object.fromEntries(Object.entries(times).map(([name, time]) => [name, time.summary()])),
    });
  } finally {
    stopping.abort();
    await Promise.allSettled(loops);
    for (const own of runtimes) await own.close();
  }
  if (complete) await measureRead(measured);
}

async function measureRead({ open, incidentInEvery }: Case): Promise<void> {
  const reader = new PostgresqlIncidentSnapshotReader({
    runtime, maxAgeMs: 86_400_000, maxProcesses: 10_000, maxIncidentsPerProcess: 1_000, maxIncidents: 10_000,
  });
  const time = timer();
  let answer = await time.of(async () => await reader.read());
  for (let turn = 1; turn < 10; turn += 1) answer = await time.of(async () => await reader.read());
  assert.equal(answer.value.incidents.length, Math.floor(open / incidentInEvery));
  report({ kind: "read", open, incidents: answer.value.incidents.length, answerBytes: Buffer.byteLength(JSON.stringify(answer.value)), ...time.summary() });
}

function failedEffect(processInstanceId: string) {
  const effectId = { processInstanceId, elementId: "Pay", activation: 1 } as const;
  const incidentId = { effectId, generation: 1 } as const;
  return {
    incident: {
      kind: "effectExecutionFailed", id: incidentId,
      effect: { id: effectId, descriptor: { protocol: "demo", operation: "invoke" }, arguments: [] },
    },
    interactions: [{ kind: "retryIncident", incidentId }],
  } as const;
}

const begun = performance.now();
await migrateOperateDatabase(baseUrl);
try {
  await resetOperateDatabase(runtime);
  for (const measured of cases) {
    if (performance.now() - begun + longestRoundMs > limitMs) report({ kind: "left out for want of time", ...measured });
    else await measureRound(measured);
  }
} finally {
  await runtime.close();
}
report({ kind: "end", allMs: Math.round(performance.now() - begun) });
