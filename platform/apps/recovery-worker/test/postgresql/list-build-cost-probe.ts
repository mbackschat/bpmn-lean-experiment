/**
 * Measures how long one generation of a shared list (`work` or `incident`, the first argument) takes beside many open
 * instances. Real: both repositories, the candidate source, the lease store, the recovery loop, the recovery step, the
 * worker's outcome mapping, the reader and the reader's service. Simulated: the engine, which answers one instance after a
 * fixed time. Every result is one line `LIST-BUILD-COST <JSON>`; the probe ends by itself and names what it left out.
 * It is removed after the measurement and is no test.
 */
import { randomUUID } from "node:crypto";
import { setTimeout as wait } from "node:timers/promises";

import { PostgresqlDefinitionRepository } from "@bpmn-lean/platform-definitions";
import {
  incidentSnapshotTables,
  OperatePostgresqlRecoveryFamily,
  PostgresqlIncidentSnapshotReader,
  PostgresqlIncidentSnapshotRecoveryStep,
  PostgresqlIncidentSnapshotService,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlIncidentSnapshotRecoveryStepOptions } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { deleteReplacedSnapshots, PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryLeaseStore, RecoveryLoopOptions, SnapshotTables } from "@bpmn-lean/platform-recovery-runtime";
import {
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  PostgresqlWorkSnapshotReader,
  PostgresqlWorkSnapshotRecoveryStep,
  PostgresqlWorkSnapshotService,
  WorkPostgresqlRecoveryFamily,
  workSnapshotTables,
} from "@bpmn-lean/platform-work";

import { migrateOperateDatabase } from "../../../../modules/operate/test/postgresql/postgresql-operate-test-support.ts";
import { mapOperateRecoveryStep, mapWorkSnapshotRecoveryStep } from "../../src/family-loops.ts";

// The recovery worker does not depend on the identity policy, so it is loaded from its build.
const identity = await import(
  new URL("../../../../foundation/identity-policy/dist/index.js", import.meta.url).href
) as typeof import("@bpmn-lean/platform-identity-policy");

const list = process.argv[2];
if (list !== "work" && list !== "incident") throw new TypeError("the first argument is work or incident");
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
if (baseUrl === undefined) throw new TypeError("BPMN_TEST_POSTGRES_URL is required");

const limitMs = 440_000;
const longestRoundMs = 90_000;
const repetitions = 3;
const populations = [100, 300, 1_000] as const;
const answerTimes = [0, 5, 20] as const;
/** Beside concurrency 1, the worker's default, which the base rounds measure. */
const furtherConcurrency = { open: 300, values: [4, 8] } as const;
/** High enough that no ceiling of the list is met. */
const raised = 10_000;

const report = (value: Readonly<Record<string, unknown>>) => { process.stdout.write(`LIST-BUILD-COST ${JSON.stringify({ list, ...value })}\n`); };
const begun = performance.now();
setTimeout(() => {
  report({ kind: "cut off by the watchdog", afterMs: Math.round(performance.now() - begun) });
  process.exit(1);
}, limitMs + 100_000).unref();

/** The recovery worker's own database settings (`apps/recovery-worker/src/config.ts`, defaults). */
function database(applicationName: string): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString: baseUrl!,
    applicationName,
    maxConnections: 16,
    connectionTimeoutMs: 5_000,
    idleTimeoutMs: 30_000,
    queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 5_000,
  });
}

const observer = database("list-build-cost-observer");

/** Time the simulated engine held its answers, added over all questions, so it overlaps beside concurrency. */
let engineMs = 0;
let questions = 0;
async function engineAnswers(answerMs: number): Promise<void> {
  questions += 1;
  if (answerMs === 0) return;
  const from = performance.now();
  await wait(answerMs);
  engineMs += performance.now() - from;
}

const numberOf = (processInstanceId: string) => Number(processInstanceId.slice(-5));

type Claimed = Parameters<RecoveryLoopOptions["handle"]>;
type Shared = Readonly<{
  family: string;
  tables: SnapshotTables;
  register(runtime: PostgresqlRuntime, processInstanceId: string): Promise<void>;
  bind(runtime: PostgresqlRuntime, answerMs: number): Readonly<{
    listKeys(refreshAfterMs: number): ReturnType<RecoveryLoopOptions["listCandidateKeys"]>;
    handle(...claimed: Claimed): ReturnType<RecoveryLoopOptions["handle"]>;
  }>;
  /** One reading of the finished list as the server's service gives it, with the number of entries it must hold. */
  read(open: number): Promise<Readonly<{ entries: number; expected: number; unread: number; answer: unknown }>>;
}>;

function publication(processInstanceId: string) {
  return {
    instance: {
      processInstanceId,
      definition: {
        processId: "Process_Review",
        version: 1,
        source: { kind: "bpmnSource", id: "review.bpmn", sha256: "a".repeat(64), byteLength: 4_096, declaredEncoding: null, decodedAs: "UTF-8" },
        semanticProfile: "profile-list-build-cost",
        startCapabilities: { messageStarts: [], timerStarts: [] },
        sourceOverlay: null,
      },
    },
    locator: `locator:${processInstanceId}`,
  } as const;
}

const work: Shared = {
  family: WorkPostgresqlRecoveryFamily.WorkSnapshot,
  tables: workSnapshotTables,
  register: async (runtime, id) => { await new PostgresqlWorkRepository(runtime).recordConfirmedProcessInstance(publication(id)); },
  bind: (runtime, answerMs) => {
    const source = new PostgresqlWorkRecoveryCandidateSource(runtime);
    const definitions = new PostgresqlDefinitionRepository(runtime);
    const step = new PostgresqlWorkSnapshotRecoveryStep({
      runtime,
      maxTasks: 1_000,
      ends: { hasKnownEnd: async () => false },
      // The worker's own catalog reader; no version is stored, so it asks the database and finds none.
      catalogs: { readHumanTaskCatalog: async (reference) => await definitions.getHumanTaskCatalog(reference) },
      gateway: {
        observeOpenWork: async ({ hostingProcessInstanceId: id }) => {
          await engineAnswers(answerMs);
          return {
            status: "open",
            unsupportedTasks: [],
            openUserTasks: [{
              id: { processInstanceId: id, elementId: "Review", activation: 1 },
              name: "Review the request",
              state: "active",
              metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } },
            }],
          };
        },
      },
    });
    return {
      listKeys: async (refreshAfterMs) => await source.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 1_000, refreshAfterMs),
      handle: async (lease, context) => mapWorkSnapshotRecoveryStep(await step.prepare(lease.itemKey, context)),
    };
  },
  read: async (open) => {
    const { value } = await new PostgresqlWorkSnapshotService({
      reader: new PostgresqlWorkSnapshotReader({ runtime: observer, maxAgeMs: 86_400_000, maxProcesses: raised, maxTasks: raised }),
      actors: new identity.FakeActorResolver({ id: "demo-user", groups: ["reviewers"] }),
      authorization: new identity.TaskAuthorizationPolicy(),
      operationsAuthorization: new identity.OperationsAuthorizationPolicy("operators"),
    }).listTasks();
    return { entries: value.tasks.length, expected: open, unread: value.unread === undefined ? 0 : 1, answer: value };
  },
};

const incident: Shared = {
  family: OperatePostgresqlRecoveryFamily.IncidentSnapshot,
  tables: incidentSnapshotTables,
  register: async (runtime, id) => { await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(publication(id)); },
  bind: (runtime, answerMs) => {
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const gateway: PostgresqlIncidentSnapshotRecoveryStepOptions["gateway"] = {
      observeIncidents: async ({ hostingProcessInstanceId: id }) => {
        await engineAnswers(answerMs);
        return {
          status: "observed", heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
          incidents: numberOf(id) % 10 === 0 ? [failedEffect(id)] : [],
        };
      },
    };
    const step = new PostgresqlIncidentSnapshotRecoveryStep({ runtime, gateway, maxIncidentsPerProcess: 1_000 });
    return {
      listKeys: async (refreshAfterMs) =>
        await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 1_000, refreshAfterMs),
      handle: async (lease, context) => mapOperateRecoveryStep(await step.prepare(lease.itemKey, context)),
    };
  },
  read: async (open) => {
    const { value } = await new PostgresqlIncidentSnapshotService(new PostgresqlIncidentSnapshotReader({
      runtime: observer, maxAgeMs: 86_400_000, maxProcesses: raised, maxIncidentsPerProcess: 1_000, maxIncidents: raised,
    })).currentSnapshot();
    return { entries: value.incidents.length, expected: Math.floor(open / 10), unread: value.unread === undefined ? 0 : 1, answer: value };
  },
};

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

const shared = list === "work" ? work : incident;

/** Empties the tables of the list and registers `open` instances through the real repository. */
async function populate(open: number): Promise<void> {
  const prefix = list === "work" ? "work" : "operate";
  const snapshot = list === "work" ? "work_snapshot" : "operate_incident_snapshot";
  const registrations = list === "work" ? "work_processes" : "operate_process_instances";
  await observer.query({
    text: `
      TRUNCATE bpmn_platform.${registrations}, bpmn_platform.${snapshot}_control,
        bpmn_platform.${snapshot}_generations, bpmn_platform.recovery_leases CASCADE;
      INSERT INTO bpmn_platform.${snapshot}_control (singleton, population_head, next_generation) VALUES (true, 0, 1)
    `,
  });
  let started = 0;
  await Promise.all(Array.from({ length: 8 }, async () => {
    while (started < open) {
      started += 1;
      await shared.register(observer, `${prefix}-${String(started).padStart(5, "0")}`);
    }
  }));
  await observer.query({ text: "ANALYZE" });
}

async function completedGeneration(): Promise<number> {
  const { rows } = await observer.query({
    text: `SELECT coalesce(completed_generation, 0)::int AS generation FROM ${shared.tables.control}`,
  });
  return Number(rows[0]?.generation);
}

type Round = Readonly<{
  wallMs: number; msPerInstance: number; platformMs: number; engineMs: number; idleMs: number; firstListMs: number; listMs: number; claimMs: number;
  stepMs: number; writeMs: number; otherMs: number | null;
}>;
const rounds = new Map<string, { case: Readonly<Record<string, number>>; results: Round[] }>();
const lastWallMs = new Map<string, number>();
const reads = new Map<number, number[]>();
const leftOut: string[] = [];

async function round(open: number, answerMs: number, concurrency: number, repetition: number): Promise<void> {
  const key = `open=${String(open)} answerMs=${String(answerMs)} concurrency=${String(concurrency)}`;
  const expectedMs = lastWallMs.get(key) ?? open * (25 + answerMs) / Math.min(concurrency, 3);
  if (performance.now() - begun + expectedMs * 1.2 > limitMs) {
    leftOut.push(`repetition=${String(repetition)} ${key}`);
    return;
  }
  await observer.query({ text: "TRUNCATE bpmn_platform.recovery_leases" });
  const runtime = database("list-build-cost-worker");
  const before = await completedGeneration();
  // The generation before is older than a millisecond, so the first listing begins a new one.
  await wait(5);
  const spent = { list: 0, claim: 0, step: 0, write: 0, idle: 0 };
  const calls = { list: 0, claim: 0, step: 0, write: 0, retry: 0, batches: 0 };
  const timed = async <Result>(name: "list" | "claim" | "step" | "write", run: () => Promise<Result>): Promise<Result> => {
    const from = performance.now();
    calls[name] += 1;
    try { return await run(); } finally { spent[name] += performance.now() - from; }
  };
  engineMs = 0;
  questions = 0;
  let firstClaimAt: number | null = null;
  let firstListMs = 0;
  let batchEndedAt: number | null = null;
  const stored = new PostgresqlRecoveryLeaseStore(runtime);
  const store: RecoveryLeaseStore = {
    claimCandidates: async (input) => {
      if (firstClaimAt === null) {
        // The listing that began the generation and gave it its items came before the first claim.
        firstClaimAt = performance.now();
        firstListMs = spent.list;
        spent.list = 0;
      }
      return await timed("claim", async () => await stored.claimCandidates(input));
    },
    applyWhileOwned: async (lease, apply) => await stored.applyWhileOwned(lease, apply),
    complete: async (lease, apply) => await timed("write", async () => await stored.complete(lease, apply)),
    retry: async (lease, input) => { calls.retry += 1; return await stored.retry(lease, input); },
    fail: async (lease, input) => await stored.fail(lease, input),
  };
  const bound = shared.bind(runtime, answerMs);
  const failures: unknown[] = [];
  const stopping = new AbortController();
  let refreshAfterMs = 1;
  const from = performance.now();
  const loop = new RecoveryLoop(store, {
    family: shared.family,
    workerId: Uint8Array.of(1),
    batchSize: 100,
    leaseDurationMs: 30_000,
    itemDeadlineMs: 10_000,
    retryDelayMs: 1_000,
    concurrency,
    pollingDelayMs: 250,
    createLeaseToken: randomUUID,
    listCandidateKeys: async () => {
      if (batchEndedAt !== null) spent.idle += performance.now() - batchEndedAt;
      batchEndedAt = null;
      const keys = await timed("list", async () => await bound.listKeys(refreshAfterMs));
      refreshAfterMs = 86_400_000;
      return keys;
    },
    handle: async (lease, context) => await timed("step", async () => await bound.handle(lease, context)),
    reportFailure: (error) => { failures.push(error); },
  }).runUntilAborted(stopping.signal, () => { calls.batches += 1; batchEndedAt = performance.now(); });
  let complete = false;
  let completedAt = 0;
  let times = { ...spent };
  let engineAtEnd = 0;
  try {
    while (!(complete = await completedGeneration() > before) && performance.now() - from < longestRoundMs) await wait(20);
    completedAt = performance.now();
    times = { ...spent };
    engineAtEnd = engineMs;
  } finally {
    stopping.abort();
    await loop.catch((error: unknown) => { failures.push(error); });
    await runtime.close();
  }
  const wallMs = completedAt - (firstClaimAt ?? from);
  lastWallMs.set(key, completedAt - from);
  const stateOf = await observer.query({
    text: `
      SELECT
        (SELECT count(*)::int FROM ${shared.tables.items} AS item WHERE item.generation = header.generation AND item.state = 'succeeded') AS read,
        extract(epoch FROM clock_timestamp() - header.observed_after_at) * 1000 AS oldest_age,
        (SELECT coalesce(sum(pg_column_size(item.*)), 0)::int FROM ${shared.tables.items} AS item WHERE item.generation = header.generation) AS item_bytes,
        (SELECT count(*)::int FROM ${shared.tables.contents} AS content WHERE content.generation = header.generation) AS content_rows,
        (SELECT coalesce(sum(pg_column_size(content.*)), 0)::int FROM ${shared.tables.contents} AS content WHERE content.generation = header.generation) AS content_bytes
      FROM ${shared.tables.generations} AS header
      WHERE header.generation = (SELECT completed_generation FROM ${shared.tables.control})
    `,
  });
  const state = complete ? stateOf.rows[0] : undefined;
  // The phases count from the first claim to the completed generation; all but the engine's time is the platform's, database and process.
  const platformMs = times.list + times.claim + (times.step - engineAtEnd) + times.write;
  const result: Round = {
    wallMs: Math.round(wallMs),
    msPerInstance: Number((wallMs / open).toFixed(2)),
    platformMs: Math.round(platformMs),
    engineMs: Math.round(engineAtEnd),
    idleMs: Math.round(times.idle),
    firstListMs: Math.round(firstListMs),
    listMs: Math.round(times.list),
    claimMs: Math.round(times.claim),
    stepMs: Math.round(times.step),
    writeMs: Math.round(times.write),
    otherMs: concurrency === 1 ? Math.round(wallMs - platformMs - engineAtEnd - times.idle) : null,
  };
  report({
    kind: "round", repetition, open, answerMs, concurrency, complete, ...result,
    steps: calls.step, engineQuestions: questions, batches: calls.batches, listings: calls.list, claims: calls.claim, writes: calls.write, retries: calls.retry,
    read: state?.read ?? null,
    oldestReadingAgeAtCompletionMs: state === undefined ? null : Math.round(Number(state.oldest_age)),
    itemBytes: state?.item_bytes ?? null, contentRows: state?.content_rows ?? null, contentBytes: state?.content_bytes ?? null,
    failureCount: failures.length, failures: failures.slice(0, 3).map(String),
  });
  if (complete && failures.length === 0 && state?.read === open) {
    const entry = rounds.get(key) ?? { case: { open, answerMs, concurrency }, results: [] };
    entry.results.push(result);
    rounds.set(key, entry);
  }
  // As the worker's clean-up family would, outside the measured time.
  while (await observer.transaction(async (session) => await deleteReplacedSnapshots(session, shared.tables)) > 0);
}

async function measureRead(open: number, repetition: number): Promise<void> {
  const times: number[] = [];
  let answer = await shared.read(open);
  for (let turn = 0; turn < 5; turn += 1) {
    const from = performance.now();
    answer = await shared.read(open);
    times.push(performance.now() - from);
  }
  reads.set(open, [...reads.get(open) ?? [], ...times]);
  report({
    kind: "read", repetition, open, entries: answer.entries, expectedEntries: answer.expected, tellsUnread: answer.unread === 1, answerBytes: Buffer.byteLength(JSON.stringify(answer.answer)),
    ...spread(times),
  });
}

function spread(values: readonly number[]) {
  const sorted = values.toSorted((left, right) => left - right);
  const middle = (sorted.length - 1) / 2;
  const median = (sorted[Math.floor(middle)]! + sorted[Math.ceil(middle)]!) / 2;
  return { n: sorted.length, median: Number(median.toFixed(2)), min: Number(sorted[0]!.toFixed(2)), max: Number(sorted.at(-1)!.toFixed(2)) };
}

try {
  await migrateOperateDatabase(baseUrl);
  const settings = await observer.query({
    text: "SELECT current_setting('server_version') AS version, current_setting('synchronous_commit') AS synchronous_commit, current_setting('fsync') AS fsync",
  });
  report({ kind: "database", ...settings.rows[0] });
  for (let repetition = 1; repetition <= repetitions; repetition += 1) {
    for (const open of populations) {
      await populate(open);
      for (const answerMs of answerTimes) await round(open, answerMs, 1, repetition);
      if (await completedGeneration() > 0) await measureRead(open, repetition);
    }
    await populate(furtherConcurrency.open);
    for (const concurrency of furtherConcurrency.values) {
      for (const answerMs of answerTimes) await round(furtherConcurrency.open, answerMs, concurrency, repetition);
    }
  }
  for (const { case: measured, results } of rounds.values()) {
    report({
      kind: "summary", ...measured,
      ...Object.fromEntries((["wallMs", "msPerInstance", "platformMs", "engineMs", "idleMs", "firstListMs", "listMs", "claimMs", "stepMs", "writeMs"] as const)
        .map((name) => [name, spread(results.map((result) => result[name]))])),
    });
  }
  for (const [open, times] of reads) report({ kind: "read summary", open, ...spread(times) });
} finally {
  report({ kind: "end", allMs: Math.round(performance.now() - begun), leftOut });
  await observer.close();
}
