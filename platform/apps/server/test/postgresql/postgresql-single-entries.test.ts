/**
 * What a person does with one task, one incident or one held step depends on no whole list: over the HTTP routes of the
 * shared server it succeeds beside more open instances than a list may cover, and with a list older than it may be.
 */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { incidentActionPath, incidentDetailPath, workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTaskReleasePath } from "@bpmn-lean/platform-contracts";
import type { IncidentActionRequest, PublicWorkTask, WorkClaimResult } from "@bpmn-lean/platform-contracts";
import type { BpmnEngineGatewayRuntime } from "@bpmn-lean/platform-engine-gateway";
import {
  decodeOperateRecoveryCandidateKey,
  OperatePostgresqlRecoveryFamily,
  PostgresqlIncidentSnapshotRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlWorkRecoveryCandidateSource, PostgresqlWorkRepository, PostgresqlWorkSnapshotRecoveryStep, WorkPostgresqlRecoveryFamily } from "@bpmn-lean/platform-work";

import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { createSharedReplica, engineAnswering, requestJson } from "./shared-server-test-support.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("actions on single entries require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "single-entries");
  const { runtime } = database;
  /** What each hosting instance has, as the engine tells it. */
  const tasks = new Map<string, PublicWorkTask["task"]>();
  const incidents = new Map<string, ReturnType<typeof failedEffect>>();
  const holds = new Map<string, ReturnType<typeof heldStep>>();
  const completed: string[] = [];
  const reports: unknown[] = [];
  const operate = new PostgresqlProcessInstanceRepository(runtime);
  const work = new PostgresqlWorkRepository(runtime);

  before(async () => {
    await database.create();
    await database.migrate();
  });
  after(async () => { await database.drop(); });

  test("a task is opened, claimed, released and completed, an incident repeated and cancelled and a held step released, at 101 open instances and from a list older than 30 s", async () => {
    const rounds = ["above", "old"] as const;
    for (const round of rounds) {
      tasks.set(`task-${round}`, reviewTask(`task-${round}`));
      tasks.set(`caller-${round}`, reviewTask(`called-${round}`));
      incidents.set(`retry-${round}`, failedEffect(`retry-${round}`));
      incidents.set(`cancel-${round}`, failedEffect(`cancel-${round}`));
      holds.set(`held-${round}`, heldStep(`held-${round}`));
      holds.set(`calling-${round}`, heldStep(`waiting-${round}`));
    }
    const withEntries = [...tasks.keys(), ...incidents.keys(), ...holds.keys()];
    const others = Array.from({ length: 101 - withEntries.length }, (_, index) => `other-${index}`);
    for (const id of [...others, ...withEntries]) {
      await operate.recordConfirmed(processPublication(id));
      await work.recordConfirmedProcessInstance(processPublication(id));
    }
    await readBothLists();

    const servers = await Promise.all(["ann", "otto"].map(async (actorId) =>
      await createSharedReplica({ connectionString: database.connectionString, engine: engine(), reports, actorId })));
    try {
      const [ann, otto] = await Promise.all(servers.map(async (server) => await server.listen()));
      assert.equal(await openInstances(), 101);
      await actOnEach(ann!, otto!, "above");

      for (const id of others) {
        await operate.recordObservation(id, "closed");
        await work.recordObservation(id, "closed");
      }
      await runtime.query({ text: ["bpmn_platform.work_snapshot_generation", "bpmn_platform.operate_incident_snapshot_generation"].map((name) => `
        UPDATE ${name}_items SET observed_at = clock_timestamp() - interval '31 seconds' WHERE observed_at IS NOT NULL;
        UPDATE ${name}s SET observed_after_at = clock_timestamp() - interval '31 seconds' WHERE state = 'completed';
      `).join("") });
      assert.equal(await openInstances(), withEntries.length);
      await actOnEach(ann!, otto!, "old");
    } finally {
      await Promise.all(servers.map(async (server) => { await server.close(); }));
    }
    assert.deepEqual(completed, rounds.map((round) => `task-${round}`));
    assert.deepEqual(reports, []);
  });

  /** Ann works on tasks and Otto on incidents, each with the identities that they have on an open page or in a link. */
  async function actOnEach(ann: string, otto: string, round: "above" | "old"): Promise<void> {
    for (const hosting of [`task-${round}`, `caller-${round}`]) {
      const { id } = tasks.get(hosting)!;
      const opened = await requestJson(ann, workTaskPath(id), 200) as Readonly<{ workTask: PublicWorkTask }>;
      assert.deepEqual([opened.workTask.hostingInstance.processInstanceId, opened.workTask.task.id], [hosting, id]);
      await requestJson(ann, workTaskClaimPath(id), 201, put({ actionId: `claim-${hosting}`, expectedGeneration: 0 }));
      await requestJson(ann, workTaskReleasePath(id, { actionId: `release-${hosting}`, generation: 1 }), 200, { method: "DELETE" });
    }
    const { id: taskId } = tasks.get(`task-${round}`)!;
    const { workTask: { claimGeneration } } = await requestJson(ann, workTaskPath(taskId), 200) as Readonly<{ workTask: PublicWorkTask }>;
    const { claim } = await requestJson(ann, workTaskClaimPath(taskId), 201, put({ actionId: `again-${round}`, expectedGeneration: claimGeneration })) as WorkClaimResult;
    const completion = await requestJson(ann, workTaskCompletionPath(`complete-${round}`), 200, put({
      taskId, expectedClaimGeneration: claim.generation, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }],
    })) as Readonly<{ state: string }>;
    assert.equal(completion.state, "committed");

    const actions: IncidentActionRequest[] = [
      incidents.get(`retry-${round}`)!.interactions[0],
      incidents.get(`cancel-${round}`)!.interactions[1],
      ...[`held-${round}`, `calling-${round}`].map((hosting) => ({ kind: "releaseHeldStep", heldStepId: holds.get(hosting)!.id }) as const),
    ];
    const { incident } = incidents.get(`retry-${round}`)!;
    const shown = await requestJson(otto, incidentDetailPath(incident.id), 200) as Readonly<{ incident: unknown }>;
    assert.deepEqual(shown.incident, incident);
    for (const [index, interaction] of actions.entries()) {
      const actionId = `${round}-${index}`;
      // The server stores the action, and a recovery Worker sends it: nobody waits for the engine.
      assert.deepEqual(await requestJson(otto, incidentActionPath(actionId), 202, put(interaction)), { state: "indeterminate", actionId, interaction });
    }
  }

  function engine(): BpmnEngineGatewayRuntime {
    return {
      population: "bpmn-semantic",
      gateway: engineAnswering(), scheduleHost: engineAnswering(), timerStarts: engineAnswering(), messageStartHost: engineAnswering(),
      processExecution: engineAnswering(), processFlowNodeOccurrences: engineAnswering(),
      processOperations: engineAnswering({ observeIncidents: observedIncidents }),
      processWork: engineAnswering({
        readWorkDetail: async ({ hostingProcessInstanceId, inputVariableNames }: Readonly<{ hostingProcessInstanceId: string; inputVariableNames: readonly string[] }>) => ({
          status: "found",
          detail: {
            task: structuredClone(tasks.get(hostingProcessInstanceId)),
            inputVariables: inputVariableNames.map((name) => ({ name, value: { kind: "boolean", value: false } })),
          },
        }),
        completeWork: async ({ hostingProcessInstanceId, stimulus: { commandId } }: Readonly<{ hostingProcessInstanceId: string; stimulus: Readonly<{ commandId: string }> }>) => {
          completed.push(hostingProcessInstanceId);
          return { kind: "semantic", commandId, outcome: "committed" };
        },
      }),
      ensureConnected: async () => undefined,
      close: async () => undefined,
    } as unknown as BpmnEngineGatewayRuntime;
  }

  async function observedIncidents({ hostingProcessInstanceId: id }: Readonly<{ hostingProcessInstanceId: string }>) {
    const [incident, held] = [incidents.get(id), holds.get(id)];
    return {
      status: "observed", unsupportedIncidents: [], untakenSteps: { known: true, untaken: [] },
      incidents: incident === undefined ? [] : [structuredClone(incident)], heldSteps: held === undefined ? [] : [structuredClone(held)],
    };
  }

  /** One round of each list, as the recovery Workers read it. */
  async function readBothLists(): Promise<void> {
    const attempt = { deadlineEpochMs: Date.now() + 30_000 };
    const incidentStep = new PostgresqlIncidentSnapshotRecoveryStep({ runtime, maxIncidentsPerProcess: 10, gateway: { observeIncidents: observedIncidents } });
    const workStep = new PostgresqlWorkSnapshotRecoveryStep({
      runtime, maxTasks: 10, ends: { hasKnownEnd: async () => false }, catalogs: { readHumanTaskCatalog: async () => null },
      gateway: {
        observeOpenWork: async ({ hostingProcessInstanceId: id }) => {
          const task = tasks.get(id);
          return { status: "open", unsupportedTasks: [], openUserTasks: task === undefined ? [] : [structuredClone(task)] };
        },
      },
    });
    const apply = async (prepared: object) => {
      assert.ok("apply" in prepared);
      await runtime.transaction(prepared.apply as (session: PostgresqlSession) => Promise<void>);
    };
    const incidentKeys = await new PostgresqlOperateRecoveryCandidateSource(runtime).listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 1_000, 30_000);
    const workKeys = await new PostgresqlWorkRecoveryCandidateSource(runtime).listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, 1_000, 30_000);
    assert.deepEqual([new Set(incidentKeys.map(decodeOperateRecoveryCandidateKey)).size, workKeys.length], [101, 101]);
    for (const key of incidentKeys) await apply(await incidentStep.prepare(key, attempt));
    for (const key of workKeys) await apply(await workStep.prepare(key, attempt));
  }

  async function openInstances(): Promise<number> {
    const { rows: [row] } = await runtime.query({
      text: `
        SELECT
          (SELECT count(*)::int FROM bpmn_platform.operate_process_instances WHERE observation <> 'closed') AS operate,
          (SELECT count(*)::int FROM bpmn_platform.work_processes WHERE observation <> 'closed') AS work
      `,
    });
    assert.equal(row?.operate, row?.work);
    return Number(row?.work);
  }
}

function put(body: unknown): RequestInit {
  return { method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify(body) };
}

function reviewTask(processInstanceId: string): PublicWorkTask["task"] {
  return {
    id: { processInstanceId, elementId: "Review", activation: 1 },
    name: "Review",
    state: "active",
    metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] }, form: { fields: [{ key: "approved", type: "boolean" }] } },
  };
}

function failedEffect(processInstanceId: string) {
  const effectId = { processInstanceId, elementId: "Pay", activation: 1 } as const;
  const incidentId = { effectId, generation: 1 } as const;
  return {
    incident: {
      kind: "effectExecutionFailed", id: incidentId,
      effect: { id: effectId, descriptor: { protocol: "demo", operation: "invoke" }, arguments: [] },
    },
    interactions: [{ kind: "retryIncident", incidentId }, { kind: "cancelIncidentProcess", processInstanceId, incidentId }],
  } as const;
}

function heldStep(processInstanceId: string) {
  return {
    id: { life: "life-1", number: 3, occurrence: { processInstanceId, elementId: "Send", activation: 1 } },
    heldAt: "2026-12-29T00:00:00.000Z", reason: "answerTooLarge", received: "answer",
  } as const;
}
