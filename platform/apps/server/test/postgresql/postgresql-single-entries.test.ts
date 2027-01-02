/**
 * What a person sees in the two lists and does with one task, one incident or one held step, over the HTTP routes of the
 * shared server: neither many open instances nor an old or damaged reading takes a list or an entry from anybody.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { after, before, test } from "node:test";
import { setTimeout as wait } from "node:timers/promises";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import { incidentActionPath, incidentDetailPath, incidentsPath, workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTaskReleasePath, workTasksPath } from "@bpmn-lean/platform-contracts";
import type { IncidentActionRequest, PublicIncidentSnapshot, PublicWorkTask, WorkClaimResult, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import { PostgresqlDefinitionRepository } from "@bpmn-lean/platform-definitions";
import { instanceCallersWithin } from "@bpmn-lean/platform-engine-gateway";
import type { BpmnEngineGatewayRuntime } from "@bpmn-lean/platform-engine-gateway";
import { PostgresqlOpenIncidents, PostgresqlProcessInstanceRepository, readPostgresqlBusinessKeys } from "@bpmn-lean/platform-operate";
import { PostgresqlOpenTasks, PostgresqlWorkRepository } from "@bpmn-lean/platform-work";

import { beginReading, emptyReadings, lookAtList } from "../../../../foundation/recovery-runtime/test/support/stored-reading.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { noForms } from "../../../../modules/work/test/support/stored-open-tasks.ts";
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
    await database.createMigrated();
    await new PostgresqlExactArtifactStore(runtime).put({ sha256: definition.source.sha256, bytes: file });
    assert.equal((await new PostgresqlDefinitionRepository(runtime).allocateNext(definition, null, [])).version, definition.version);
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
      await operate.recordConfirmed(publication(id));
      await work.recordConfirmedProcessInstance(publication(id));
    }
    await readBothLists();

    const servers = await Promise.all(["ann", "otto"].map(async (actorId) =>
      await createSharedReplica({ connectionString: database.connectionString, engine: engine(), reports, actorId })));
    try {
      const [ann, otto] = await Promise.all(servers.map(async (server) => await server.listen()));
      assert.equal(await openInstances(), 101);
      const [tasksAbove, incidentsAbove] = await bothLists(ann!, otto!);
      assert.deepEqual([tasksAbove.tasks.length, tasksAbove.unread, tasksAbove.aged], [4, undefined, undefined]);
      assert.deepEqual([incidentsAbove.incidents.length, incidentsAbove.heldSteps?.length, incidentsAbove.unread, incidentsAbove.aged], [4, 4, undefined, undefined]);
      await actOnEach(ann!, otto!, "above");

      for (const id of others) {
        await operate.recordObservation(id, "closed");
        await work.recordObservation(id, "closed");
      }
      await runtime.query({ text: `
        UPDATE bpmn_platform.instance_look SET began_at_epoch_ms = began_at_epoch_ms - 31000;
        UPDATE bpmn_platform.instance_readings SET read_at_epoch_ms = read_at_epoch_ms - 31000, listed_at_epoch_ms = listed_at_epoch_ms - 31000;
      ` });
      assert.equal(await openInstances(), withEntries.length);
      // The statements above changed the times of what the servers share.
      await untilReadAnew(ann!);
      const [tasksOld, incidentsOld] = await bothLists(ann!, otto!);
      for (const { aged } of [tasksOld, incidentsOld]) {
        assert.deepEqual([aged?.processInstances, aged?.ofProcessInstances], [withEntries.length, withEntries.length]);
        assert.ok(Date.now() - aged!.oldestEpochMs >= 31_000);
      }
      await actOnEach(ann!, otto!, "old");
    } finally {
      await Promise.all(servers.map(async (server) => { await server.close(); }));
    }
    assert.deepEqual(completed, rounds.map((round) => `task-${round}`));
    assert.deepEqual(reports, []);
  });

  test("one damaged instance and more entries than a list shows take neither list from anybody, and are told", async () => {
    await runtime.query({ text: "TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.work_processes CASCADE; UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = 0; UPDATE bpmn_platform.work_snapshot_control SET population_head = 0" });
    await runtime.query({ text: emptyReadings });
    for (const entries of [tasks, incidents, holds]) entries.clear();
    const ids = Array.from({ length: 502 }, (_, index) => `many-${String(index).padStart(3, "0")}`);
    for (const id of ids) {
      tasks.set(id, reviewTask(id));
      incidents.set(id, failedEffect(id));
      await operate.recordConfirmed({ ...publication(id), ...(id === "many-500" ? { businessKey: "Order 4711" } : {}) });
      await work.recordConfirmedProcessInstance(publication(id));
    }
    await readBothLists();
    await runtime.query({ text: `
      UPDATE bpmn_platform.work_open_tasks SET task_json = '{}', shown_json = '{}' WHERE process_instance_id = convert_to('many-007', 'UTF8');
      UPDATE bpmn_platform.operate_open_incidents SET incident_json = '{}' WHERE process_instance_id = convert_to('many-007', 'UTF8');
    ` });
    const told: unknown[] = [];
    const servers = await Promise.all(["ann", "otto"].map(async (actorId) =>
      await createSharedReplica({ connectionString: database.connectionString, engine: engine(), reports: told, actorId })));
    try {
      const [ann, otto] = await Promise.all(servers.map(async (server) => await server.listen()));
      const last = tasks.get("many-501")!.id;
      await requestJson(ann!, workTaskClaimPath(last), 201, put({ actionId: "claim-last", expectedGeneration: 0 }));
      const [listed, failed] = await bothLists(ann!, otto!);
      // The damaged one has its place on the page and in the number, and is told as missing.
      assert.deepEqual([listed.tasks.length, listed.allTasks], [499, { counted: 502 }]);
      assert.deepEqual(listed.tasks.slice(0, 2).map(({ task }) => task.id.processInstanceId), ["many-501", "many-000"], "what Ann works on comes first, then what waits longest");
      assert.deepEqual([failed.incidents.length, failed.omittedIncidents], [500, 1]);
      for (const { unread } of [listed, failed]) assert.deepEqual(unread?.causes.map(({ cause, processInstances }) => [cause, processInstances]), [["unreadable", 1]]);
      await requestJson(otto!, incidentDetailPath(incidents.get("many-501")!.incident.id), 200);
      const isShown = (id: string) => listed.tasks.some(({ task }) => task.id.processInstanceId === id);
      assert.deepEqual([isShown("many-500"), failed.incidents.some(({ hostingInstance }) => hostingInstance.processInstanceId === "many-501")], [false, false]);
      const byKey = await requestJson(ann!, workTasksPath("order 471"), 200) as WorkTaskSnapshot;
      assert.deepEqual([byKey.tasks.map(({ task }) => task.id.processInstanceId), byKey.unsearchedBusinessKeys], [["many-500"], undefined]);
      const byName = await requestJson(ann!, workTasksPath("review many"), 200) as WorkTaskSnapshot;
      assert.deepEqual([byName.tasks.length, byName.allTasks], [499, { counted: 502 }]);
      const incident = await requestJson(otto!, incidentsPath("many-501"), 200) as PublicIncidentSnapshot;
      assert.deepEqual(incident.incidents.map(({ hostingInstance, stepName }) => [hostingInstance.processInstanceId, stepName]), [["many-501", "Charge the card"]]);
      const byStep = await requestJson(otto!, incidentsPath("charge many"), 200) as PublicIncidentSnapshot;
      assert.deepEqual([byStep.incidents.length, byStep.omittedIncidents, byStep.unsearchedStepNames], [500, 1, undefined]);
    } finally {
      await Promise.all(servers.map(async (server) => { await server.close(); }));
    }
    assert.equal(told.length, 2, "each damage is reported once, by the server whose list has it");
  });

  test("a search before every instance was read finds what was read and says that instances are missing, until all are read", async () => {
    await runtime.query({ text: "TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.work_processes CASCADE; UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = 0; UPDATE bpmn_platform.work_snapshot_control SET population_head = 0" });
    await runtime.query({ text: emptyReadings });
    for (const entries of [tasks, incidents, holds]) entries.clear();
    const ids = ["filled-1", "filled-2", "filled-3"];
    for (const id of ids) {
      tasks.set(id, reviewTask(id));
      incidents.set(id, failedEffect(id));
      await operate.recordConfirmed({ ...publication(id), businessKey: `Order 4711 ${id}` });
      await work.recordConfirmedProcessInstance(publication(id));
    }
    const servers = await Promise.all(["ann", "otto"].map(async (actorId) =>
      await createSharedReplica({ connectionString: database.connectionString, engine: engine(), reports, actorId })));
    try {
      const [ann, otto] = await Promise.all(servers.map(async (server) => await server.listen()));
      const found = async (words: string) => {
        const tasksFound = await requestJson(ann!, workTasksPath(words), 200) as WorkTaskSnapshot;
        const incidentsFound = await requestJson(otto!, incidentsPath(words), 200) as PublicIncidentSnapshot;
        return [
          [tasksFound.tasks.map(({ task }) => task.id.processInstanceId).toSorted(), tasksFound.unread?.causes.map(({ cause, processInstances }) => [cause, processInstances])],
          [incidentsFound.incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId).toSorted(), incidentsFound.unread?.causes.map(({ cause, processInstances }) => [cause, processInstances])],
        ];
      };
      await lookAtList(runtime);
      for (const [read, unread] of [[["filled-1"], [["notReadYet", 2]]], [ids, undefined]] as const) {
        await readInstances(read);
        await untilReadAnew(ann!);
        for (const words of ["4711", "review filled", "charge filled"]) {
          const [tasksFound, incidentsFound] = await found(words);
          if (words !== "charge filled") assert.deepEqual(tasksFound, [read, unread], `${words} among the tasks`);
          if (words !== "review filled") assert.deepEqual(incidentsFound, [read, unread], `${words} among the incidents`);
        }
        assert.deepEqual(await found("filled-3"), read.length === 1 ? [[[], unread], [[], unread]] : [[["filled-3"], undefined], [["filled-3"], undefined]], "nothing found is not told as nothing there");
      }
    } finally {
      await Promise.all(servers.map(async (server) => { await server.close(); }));
    }
    assert.deepEqual(reports, []);
  });

  /** Until a server has read anew what it shares: for the incidents two seconds, and for what the list of tasks tells beside its tasks five, after which one more look still gets the last one. */
  async function untilReadAnew(ann: string): Promise<void> {
    await wait(5_100);
    await requestJson(ann, workTasksPath(), 200);
    await wait(1_000);
  }

  async function bothLists(ann: string, otto: string): Promise<readonly [WorkTaskSnapshot, PublicIncidentSnapshot]> {
    return [await requestJson(ann, workTasksPath(), 200) as WorkTaskSnapshot, await requestJson(otto, incidentsPath(), 200) as PublicIncidentSnapshot];
  }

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

  /** Reads every open instance once, as the recovery Workers do. */
  async function readBothLists(): Promise<void> {
    const { rows } = await runtime.query({ text: "SELECT process_instance_id FROM bpmn_platform.open_instances" });
    await readInstances(rows.map(({ process_instance_id: key }) => Buffer.from(key as Uint8Array).toString()));
    await lookAtList(runtime);
  }

  /** As the recovery Worker reads them, which stores the business keys with the tasks: a search looks for them there. */
  async function readInstances(ids: readonly string[]): Promise<void> {
    const openIncidents = new PostgresqlOpenIncidents({ maxIncidentsPerProcess: 10 });
    const openTasks = new PostgresqlOpenTasks({ maxTasks: 10, catalogs: noForms, readBusinessKeys: readPostgresqlBusinessKeys, callersWithin: instanceCallersWithin });
    for (const id of ids) {
      await (await beginReading(runtime, id, async () => {
        const [hosting, workRegistration] = [await openIncidents.registered(runtime, id), await openTasks.registered(runtime, id)];
        if (hosting === null || "damage" in hosting || workRegistration === null || "damage" in workRegistration) return assert.fail(`${id} is not registered`);
        const task = tasks.get(id);
        return [
          openIncidents.prepare(hosting, await observedIncidents({ hostingProcessInstanceId: id })),
          await openTasks.prepare(workRegistration, { status: "open", unsupportedTasks: [], openUserTasks: task === undefined ? [] : [task] }, false),
        ];
      }))();
    }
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

/** The file that every instance here came with. */
const file = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions_Operate" targetNamespace="urn:test">
  <bpmn:process id="Process_Operate" isExecutable="true">
    <bpmn:userTask id="Review" name="Review" />
    <bpmn:serviceTask id="Pay" name="Charge the card" />
    <bpmn:serviceTask id="Send" name="Send the letter" />
  </bpmn:process>
</bpmn:definitions>`);
const published = processPublication("").instance.definition;
const definition = { ...published, source: { ...published.source, sha256: createHash("sha256").update(file).digest("hex"), byteLength: file.byteLength } };
const publication = (processInstanceId: string) => ({ ...processPublication(processInstanceId), instance: { processInstanceId, definition } });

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
      effect: { id: effectId, descriptor: { protocol: "demo", operation: "invoke" }, withheldInputs: 0 },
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
