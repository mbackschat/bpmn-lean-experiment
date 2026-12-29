/** The incident and the Work list over a database of their own, as the Workers build them and the servers read them. */
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import {
  incidentSnapshotTables,
  OperatePostgresqlRecoveryFamily,
  PostgresqlIncidentSnapshotReader,
  PostgresqlIncidentSnapshotRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";
import {
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  PostgresqlWorkSnapshotReader,
  PostgresqlWorkSnapshotRecoveryStep,
  WorkPostgresqlRecoveryFamily,
  workSnapshotTables,
} from "@bpmn-lean/platform-work";

import { processPublication } from "../../../../../modules/operate/test/support/process-instance-repository-contract.ts";

const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../../${owner}/migrations`, import.meta.url)));
const maxAgeMs = 60_000;
const attempt = { get deadlineEpochMs() { return Date.now() + 10_000; } };

/** A database of its own beside the one of `baseUrl`, empty until it is created and migrated. */
export function snapshotDatabase(baseUrl: string, name: string) {
  const databaseName = `bpmn_${name.replaceAll("-", "_")}_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string, maxConnections: number) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, `${name}-admin`, 1);
  const runtime = connect(connectionString, name, 12);
  return {
    runtime,
    connectionString,
    create: async () => { await admin.query({ text: `CREATE DATABASE "${databaseName}"` }); },
    /** Applies the migrations up to `last`, by default all of them. */
    migrate: async (last = Number.MAX_SAFE_INTEGER) => {
      const prefix = await mkdtemp(join(tmpdir(), `${name}-`));
      try {
        for (const directory of migrationDirectories) for (const file of await readdir(directory)) {
          if (Number(file.slice(0, 4)) <= last) await copyFile(join(directory, file), join(prefix, file));
        }
        await runPostgresqlMigrations({ connectionString, migrationDirectories: [prefix] });
      } finally { await rm(prefix, { recursive: true, force: true }); }
    },
    drop: async () => {
      try { await runtime.close(); } finally {
        try { await admin.query({ text: `DROP DATABASE IF EXISTS "${databaseName}" WITH (FORCE)` }); }
        finally { await admin.close(); }
      }
    },
  };
}

/**
 * Each list as its Workers and its reader have it. The engine answers with one incident and one task for every instance but the
 * ones named `silent…`.
 */
function listsOver(runtime: PostgresqlRuntime, operate: PostgresqlProcessInstanceRepository, work: PostgresqlWorkRepository) {
  const incidents = new PostgresqlOperateRecoveryCandidateSource(runtime);
  const incidentStep = new PostgresqlIncidentSnapshotRecoveryStep({
    runtime, maxIncidentsPerProcess: 10,
    gateway: {
      observeIncidents: async ({ hostingProcessInstanceId: id }) => id.startsWith("silent") ? { status: "unavailable" } : {
        status: "observed", incidents: [failedEffect(id)], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
      },
    },
  });
  const tasks = new PostgresqlWorkRecoveryCandidateSource(runtime);
  const workStep = new PostgresqlWorkSnapshotRecoveryStep({
    runtime, maxTasks: 10, ends: { hasKnownEnd: async () => false }, catalogs: { readHumanTaskCatalog: async () => null },
    gateway: {
      observeOpenWork: async ({ hostingProcessInstanceId: id }) => id.startsWith("silent") ? { status: "unavailable" } : {
        status: "open", unsupportedTasks: [],
        openUserTasks: [{ id: { processInstanceId: id, elementId: "Review", activation: 1 }, name: "Review", state: "active",
          metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } } }],
      },
    },
  });
  const incidentReader = new PostgresqlIncidentSnapshotReader({ runtime, maxAgeMs, maxIncidentsPerProcess: 10, shownEntries: 1_000, reportUnread: () => undefined });
  const workReader = new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs, reportUnread: () => undefined });
  return [{
    name: "incidents", tables: incidentSnapshotTables, registrations: "bpmn_platform.operate_process_instances",
    list: async (refreshAfterMs = maxAgeMs) => await incidents.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 1_000, refreshAfterMs),
    prepare: async (key: Uint8Array) => await incidentStep.prepare(key, attempt),
    replaced: async () => await incidents.listCandidateKeys(OperatePostgresqlRecoveryFamily.ReplacedSnapshots, 1_000),
    end: async (id: string) => { await operate.recordObservation(id, "closed"); },
    read: async () => {
      const { value, freshness } = await incidentReader.read();
      return { told: value.incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId), unread: value.unread?.instances ?? [], aged: value.aged, from: freshness!.observedAfterEpochMs };
    },
  }, {
    name: "work", tables: workSnapshotTables, registrations: "bpmn_platform.work_processes",
    list: async (refreshAfterMs = maxAgeMs) => await tasks.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 1_000, refreshAfterMs),
    prepare: async (key: Uint8Array) => await workStep.prepare(key, attempt),
    replaced: async () => await tasks.listCandidateKeys(WorkPostgresqlRecoveryFamily.ReplacedSnapshots, 1_000),
    end: async (id: string) => { await work.recordObservation(id, "closed"); },
    read: async () => {
      const { value, freshness } = await workReader.read();
      return { told: value.tasks.map(({ registration }) => registration.instance.processInstanceId), unread: value.unread, aged: value.aged, from: freshness!.observedAfterEpochMs };
    },
  }] as const;
}

export type SnapshotList = ReturnType<typeof listsOver>[number];

type Round = Readonly<{ generation: number; state: string; closed: number; items: number; contents: number }>;

/** Both lists over `runtime`, with what fills them and what goes through a round. */
export function snapshotLists(runtime: PostgresqlRuntime) {
  const operate = new PostgresqlProcessInstanceRepository(runtime);
  const work = new PostgresqlWorkRepository(runtime);
  const start = async (...ids: readonly string[]) => {
    for (const id of ids) {
      await operate.recordConfirmed(processPublication(id));
      await work.recordConfirmedProcessInstance(processPublication(id));
    }
  };

  const lists = () => listsOver(runtime, operate, work);

  /** Asks every candidate once, in a new round when the last one is older than `refreshAfterMs`. */
  async function turn({ list, prepare }: SnapshotList, refreshAfterMs = maxAgeMs): Promise<void> {
    for (const key of await list(refreshAfterMs)) {
      const result = await prepare(key);
      if ("apply" in result && result.apply !== undefined) await runtime.transaction(result.apply);
    }
  }
  /** A round of its own, since the one before is older than a millisecond. */
  async function round(list: SnapshotList): Promise<void> {
    await runtime.query({ text: "SELECT pg_sleep(0.003)" });
    await turn(list, 1);
  }
  const rounds = async ({ tables }: SnapshotList) => (await runtime.query<Round>({
    text: `
      SELECT generation::int AS generation, state, closed_count::int AS closed,
        (SELECT count(*)::int FROM ${tables.items} AS item WHERE item.generation = header.generation) AS items,
        (SELECT count(*)::int FROM ${tables.contents} AS content WHERE content.generation = header.generation) AS contents
      FROM ${tables.generations} AS header ORDER BY generation
    `,
  })).rows;
  return { start, lists, turn, round, rounds };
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
