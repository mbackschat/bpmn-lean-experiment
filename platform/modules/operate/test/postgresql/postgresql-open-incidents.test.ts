/** What is stored of the incidents, held steps and untaken steps of one instance and how the list gives it back. The life of the whole list is in `open-lists-contract.ts` of the recovery Worker. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import { PostgresqlIncidentSnapshotReader, PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { processPublication } from "../support/process-instance-repository-contract.ts";
import { storeIncidents } from "../support/stored-open-incidents.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";

const connectionString = process.env.BPMN_TEST_POSTGRES_URL;

if (connectionString === undefined) {
  test("the stored open incidents require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(connectionString, "open-incidents-test");
  const repository = new PostgresqlProcessInstanceRepository(runtime);
  before(async () => { await migrateOperateDatabase(connectionString); });
  after(async () => { await runtime.close(); });
  beforeEach(async () => { await resetOperateDatabase(runtime); });

  const reader = ({ over = runtime, perProcess = 10, shown = 100, reported }: Readonly<{ over?: PostgresqlRuntime; perProcess?: number; shown?: number; reported?: unknown[] }> = {}) =>
    new PostgresqlIncidentSnapshotReader({
      runtime: over, maxAgeMs: 60_000, maxIncidentsPerProcess: perProcess, shownEntries: shown, reportUnread: (failure) => { (reported ?? assert.fail(failure)).push(failure); },
    });
  const unreadIn = async (reported: unknown[], perProcess?: number) => {
    const { value } = await reader({ reported, ...(perProcess === undefined ? {} : { perProcess }) }).read();
    return [value.incidents.length, (value.unread?.instances ?? []).map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause])];
  };

  test("committed duplicates, a rollback and starts at once leave no gap in the population", async () => {
    await Promise.all(Array.from({ length: 6 }, async () => await repository.recordConfirmed(processPublication("duplicate"))));
    await assert.rejects(runtime.transaction(async (session) => {
      await repository.recordConfirmed(session, processPublication("rolled-back"));
      throw new Error("rollback");
    }), /rollback/u);
    await Promise.all(["one", "two", "three"].map(async (id) => await repository.recordConfirmed(processPublication(id))));
    const { rows } = await runtime.query({ text: `
      SELECT array_agg(population_ordinal::int ORDER BY population_ordinal) AS ordinals, (SELECT population_head::int FROM bpmn_platform.operate_incident_snapshot_control) AS head
      FROM bpmn_platform.operate_process_instances
    ` });
    assert.deepEqual(rows, [{ ordinals: [1, 2, 3, 4], head: 4 }]);
  });

  test("notices count toward what is told of their instance in the reader as in the writer", async () => {
    await repository.recordConfirmed(processPublication("crowded"));
    for (const [incidents, notices, fits] of [[0, 1, true], [1, 0, true], [1, 1, false], [0, 2, false]] as const) {
      const observed = {
        incidents: Array.from({ length: incidents }, (_, index) => failedEffect("crowded", `Task-${String(index)}`)),
        unsupportedIncidents: Array.from({ length: notices }, (_, index) => ({ ...notice("crowded"), elementId: `Timer-${String(index)}` })),
      };
      const unreadable = [["crowded", "unreadable"]];
      await storeIncidents(runtime, "crowded", observed);
      assert.deepEqual(await unreadIn([], 1), [fits ? incidents : 0, fits ? [] : unreadable]);
      await storeIncidents(runtime, "crowded", observed, 1);
      assert.deepEqual(await unreadIn([]), [fits ? incidents : 0, fits ? [] : unreadable]);
    }
  });

  test("stored rows that contradict each other make their instance alone unreadable, which is reported", async () => {
    for (const damage of [
      "UPDATE bpmn_platform.operate_open_incidents SET incident_json = '{}'",
      "UPDATE bpmn_platform.operate_open_incidents SET incident_element_id = 'x'",
      "UPDATE bpmn_platform.operate_process_instances SET process_id = 'x'",
      "UPDATE bpmn_platform.operate_instance_readings SET held_steps_json = '[ ]'",
      "UPDATE bpmn_platform.operate_instance_readings SET unread_cause = 'unreadable', unread_since_epoch_ms = 1, untaken_steps_json = NULL",
    ]) {
      await resetOperateDatabase(runtime);
      for (const id of ["damaged", "good"]) {
        await repository.recordConfirmed(processPublication(id));
        await storeIncidents(runtime, id, { incidents: [failedEffect(id, "Pay")] });
      }
      await runtime.query({ text: `${damage} WHERE process_instance_id = 'damaged'` });
      const reported: DiagnosedFailure[] = [];
      const [incidents] = await unreadIn(reported);
      const { unread } = (await reader({ reported: [] }).read()).value;
      assert.deepEqual([incidents, unread?.causes.map(({ cause, processInstances }) => [cause, processInstances]), reported.map(({ diagnosis }) => diagnosis)], [1, [["unreadable", 1]], [FailureDiagnosis.IncidentsUnreadable]], damage);
    }
  });

  test("a damaged column of steps that only wait leaves the instance's incident listed and is reported", async () => {
    for (const damage of ["waiting_steps_json = '{}'", `untaken_steps_json = '{ "known": true, "untaken": [] }'`]) {
      await resetOperateDatabase(runtime);
      await repository.recordConfirmed(processPublication("damaged"));
      await storeIncidents(runtime, "damaged", { incidents: [failedEffect("damaged", "Pay")] });
      await runtime.query({ text: `UPDATE bpmn_platform.operate_instance_readings SET ${damage}` });
      const reported: DiagnosedFailure[] = [];
      assert.deepEqual([await unreadIn(reported), reported.map(({ diagnosis }) => diagnosis)], [[1, []], [FailureDiagnosis.StepNoticesUnreadable]], damage);
    }
  });

  test("the list shows as many entries as it may and counts the rest, by one query, and gives everybody a copy", async () => {
    await repository.recordConfirmed(processPublication("ceiling"));
    const held = {
      id: { life: "life-1", number: 3, occurrence: { processInstanceId: "called", elementId: "Held\u0000Step", activation: 1, role: "job" } },
      heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer",
    };
    const waiting = { handler: { protocol: "demo", operation: "ship\u0000it" }, reason: "notTaken", steps: 2, since: "2026-12-28T00:00:00.000Z" } as const;
    await storeIncidents(runtime, "ceiling", {
      incidents: [failedEffect("ceiling", "A"), failedEffect("ceiling", "B")], heldSteps: [held], unsupportedIncidents: [notice("ceiling")],
      untakenSteps: { known: true, untaken: [{ ...waiting, elements: [{ elementId: "Ship", calledProcessId: "Delivery" }], among: false }] },
    }, 4);
    assert.deepEqual(await unreadIn([], 3), [0, [["ceiling", "unreadable"]]]);
    const { incidents, omittedIncidents, heldSteps, omittedHeldSteps } = (await reader({ shown: 1 }).read()).value;
    assert.deepEqual([incidents.length, omittedIncidents, heldSteps?.length, omittedHeldSteps], [1, 1, 1, undefined]);

    const asked: PostgresqlQuery[] = [];
    const list = reader({ over: { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { asked.push(query); return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime });
    const { value } = await list.read();
    assert.equal(asked.length, 1);
    assert.equal(value.incidents.length, 2);
    assert.deepEqual(value.unsupportedIncidents?.map(({ hostingInstance, entry }) => [hostingInstance.processInstanceId, entry]), [["ceiling", notice("ceiling")]]);
    assert.deepEqual(value.heldSteps?.map(({ hostingInstance, heldStep }) => [hostingInstance.processInstanceId, heldStep]), [["ceiling", held]]);
    assert.deepEqual(value.untakenSteps, { moreHandlers: 0, unknownInstances: 0, handlers: [{ ...waiting, instances: 1, morePlaces: 0,
      places: [{ processId: "Process_Operate", version: 1, calledProcessId: "Delivery", elementId: "Ship", among: false }], example: processPublication("ceiling").instance }] });
    const operation = value.incidents[0]!.incident.effect.descriptor.operation;
    Reflect.set(value.incidents[0]!.incident.effect.descriptor, "operation", "mutated");
    assert.equal((await list.read()).value.incidents[0]!.incident.effect.descriptor.operation, operation);
  });
}

function notice(processInstanceId: string) {
  return { processInstanceId, elementId: "Timer\u0000Event", reason: "timer" };
}

function failedEffect(processInstanceId: string, elementId: string) {
  const effectId = { processInstanceId, elementId, activation: 1 } as const;
  const incidentId = { effectId, generation: 1 } as const;
  return {
    incident: {
      kind: "effectExecutionFailed", id: incidentId,
      effect: { id: effectId, descriptor: { protocol: "demo", operation: "invoke" }, withheldInputs: 0 },
    },
    interactions: [{ kind: "retryIncident", incidentId }],
  } as const;
}
