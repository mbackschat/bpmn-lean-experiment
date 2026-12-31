/** The incident and the Work list over one database, as the Workers build them and the servers read them. */
import { publicUnreadInstances } from "@bpmn-lean/platform-contracts";
import {
  incidentSnapshotTables,
  OperatePostgresqlRecoveryFamily,
  PostgresqlIncidentSnapshotReader,
  PostgresqlIncidentSnapshotRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import {
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  PostgresqlWorkSnapshotReader,
  PostgresqlWorkSnapshotRecoveryStep,
  WorkPostgresqlRecoveryFamily,
  workSnapshotTables,
} from "@bpmn-lean/platform-work";

import { processPublication } from "../../../../../modules/operate/test/support/process-instance-repository-contract.ts";

const maxAgeMs = 60_000;
const attempt = { get deadlineEpochMs() { return Date.now() + 10_000; } };

/**
 * Each list as its Workers and its reader have it. The engine answers with one incident and one task for every instance but the
 * ones named `silent…` and those named `past…`, which have ended there, with a held step for those named `held…`, and for those named `parallel…` with the three tasks of a review, or
 * with none once it is in `reviewed`.
 */
function listsOver(runtime: PostgresqlRuntime, operate: PostgresqlProcessInstanceRepository, work: PostgresqlWorkRepository, reviewed: ReadonlySet<string>, sharing: Readonly<{ sharedForMs?: number }>) {
  const incidents = new PostgresqlOperateRecoveryCandidateSource(runtime);
  const incidentStep = new PostgresqlIncidentSnapshotRecoveryStep({
    runtime, maxIncidentsPerProcess: 10,
    gateway: {
      observeIncidents: async ({ hostingProcessInstanceId: id }) => id.startsWith("silent") ? { status: "unavailable" } : id.startsWith("past") ? { status: "closed" } : {
        status: "observed", incidents: [failedEffect(id)], heldSteps: id.startsWith("held") ? [heldStep(id)] : [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
      },
    },
  });
  const tasks = new PostgresqlWorkRecoveryCandidateSource(runtime);
  const workStep = new PostgresqlWorkSnapshotRecoveryStep({
    runtime, maxTasks: 10, ends: { hasKnownEnd: async () => false }, catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
    gateway: {
      observeOpenWork: async ({ hostingProcessInstanceId: id }) => id.startsWith("silent") ? { status: "unavailable" } : id.startsWith("past") ? { status: "closed" } : {
        status: "open", unsupportedTasks: [],
        openUserTasks: (!id.startsWith("parallel") ? [1] : reviewed.has(id) ? [] : [1, 2, 3]).map((activation) => ({
          id: { processInstanceId: id, elementId: "Review", activation }, name: "Review", state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } },
        })),
      },
    },
  });
  const incidentReader = new PostgresqlIncidentSnapshotReader({ runtime, maxAgeMs, maxIncidentsPerProcess: 10, shownEntries: 1_000, reportUnread: () => undefined, ...sharing });
  const workReader = new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs, reportUnread: () => undefined, ...sharing });
  return [{
    name: "incidents", tables: incidentSnapshotTables, registrations: "bpmn_platform.operate_process_instances",
    list: async (refreshAfterMs = maxAgeMs) => await incidents.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 1_000, refreshAfterMs),
    prepare: async (key: Uint8Array) => await incidentStep.prepare(key, attempt),
    replaced: async () => await incidents.listCandidateKeys(OperatePostgresqlRecoveryFamily.ReplacedSnapshots, 1_000),
    end: async (id: string) => { await operate.recordObservation(id, "closed"); },
    read: async () => {
      const { value, freshness } = await incidentReader.read();
      return { told: value.incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId), unread: value.unread?.causes ?? [], lost: value.lostRecords ?? 0, lostTasks: value.lostTaskRecords ?? 0,
        mayBeOver: [...value.incidents, ...value.heldSteps ?? []].filter(({ mayBeOver }) => mayBeOver).map(({ hostingInstance }) => hostingInstance.processInstanceId), held: (value.heldSteps ?? []).map(({ hostingInstance }) => hostingInstance.processInstanceId), aged: value.aged, from: freshness!.observedAfterEpochMs };
    },
  }, {
    name: "work", tables: workSnapshotTables, registrations: "bpmn_platform.work_processes",
    list: async (refreshAfterMs = maxAgeMs) => await tasks.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 1_000, refreshAfterMs),
    prepare: async (key: Uint8Array) => await workStep.prepare(key, attempt),
    replaced: async () => await tasks.listCandidateKeys(WorkPostgresqlRecoveryFamily.ReplacedSnapshots, 1_000),
    end: async (id: string) => { await work.recordObservation(id, "closed"); },
    read: async () => {
      const { value, freshness } = await workReader.read();
      return { told: value.tasks.map(({ registration }) => registration.instance.processInstanceId),
        mayBeOver: value.tasks.filter(({ mayBeOver }) => mayBeOver).map(({ registration }) => registration.instance.processInstanceId), claims: value.tasks.map(({ claim }) => [claim.claim?.actorId ?? null, claim.claimGeneration]), unread: publicUnreadInstances(value.unread)?.causes ?? [], lost: value.lostRecords ?? 0, aged: value.aged, from: freshness!.observedAfterEpochMs };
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

  const reviewed = new Set<string>();
  const lists = (sharing: Readonly<{ sharedForMs?: number }> = {}) => listsOver(runtime, operate, work, reviewed, sharing);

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
  return { start, lists, reviewed, turn, round, rounds };
}

export function heldStep(processInstanceId: string) {
  return {
    id: { life: "life", number: 1, occurrence: { processInstanceId, elementId: "Ship", activation: 1 } },
    heldAt: "2026-12-28T00:00:00.000Z", reason: "answerRefused", received: "answer",
  } as const;
}

/** The incident that the engine tells of every instance. */
export function failedEffect(processInstanceId: string) {
  const effectId = { processInstanceId, elementId: "Pay", activation: 1 } as const;
  const incidentId = { effectId, generation: 1 } as const;
  return {
    incident: {
      kind: "effectExecutionFailed", id: incidentId,
      effect: { id: effectId, descriptor: { protocol: "demo", operation: "invoke" }, withheldInputs: 0 },
    },
    interactions: [{ kind: "retryIncident", incidentId }],
  } as const;
}
