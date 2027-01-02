/** What an action on an instance and a question about one are answered once its data was deleted. */
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { InstanceDeletedError, operatorAuditExportPath, executionPublicationExportPath, executionPublicationPath, incidentActionPath, incidentDetailPath, instanceWaitingStepsPath, withoutPerson } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision } from "@bpmn-lean/platform-identity-policy";
import {
  ExecutionPublicationHttpRoutes, IncidentHttpRoutes, IncidentMutationDeliveryMode, IncidentMutationService, InstanceWaitingStepsHttpRoutes, InstanceWithoutRecord,
  OperatorAuditExportHttpRoutes,
} from "@bpmn-lean/platform-operate";
import type { IncidentActionBinding, StoredIncidentAction } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { cancellationBinding, incidentBinding } from "./support/incident-action-repository-contract.ts";

const { closeFinishedRegistration } = await import(new URL("../dist/execution-publication-storage.js", import.meta.url).href) as typeof import("../src/execution-publication-storage.ts");

const error = new InstanceDeletedError("incident-instance", { deletedAtEpochMs: Date.UTC(2027, 4, 3, 23, 59), days: 90 });
const deleted = "had ended, and its data was deleted on 2027-05-03 (UTC). Ended instances of its version are kept for 90 days.";
const refuseDeleted = async (processInstanceId: string) => { if (processInstanceId === "incident-instance") throw error; };
const fails = (what: string) => async () => assert.fail(what);

/** A service over a store that holds `stored` and takes nothing more. */
function actionsOver(stored: IncidentActionBinding | null) {
  const action = stored === null ? null : { binding: stored, state: "reserved", result: null } as unknown as StoredIncidentAction;
  return new IncidentMutationService({
    inPersonsTime: withoutPerson,
    aggregation: { registration: async () => null, publishedSubject: fails("no incident is looked for") },
    repository: { get: async () => action, reserve: fails("nothing is stored"), beginSubmission: fails("nothing is sent"), recordOutcome: fails("nothing is stored") } as never,
    gateway: {} as never, outbox: { reconcileAll: async () => undefined }, auditEvents: { create: () => assert.fail("nobody notes it") },
    deliveryMode: IncidentMutationDeliveryMode.BackgroundRecovery, reportFailure: (failure) => { throw failure; }, refuseDeleted,
  });
}

test("a repeated action on a deleted instance is told so, and only to whoever sent it", async () => {
  for (const binding of [incidentBinding("again"), cancellationBinding("again")]) {
    const service = actionsOver(binding);
    await assert.rejects(service.submitAuthorized({ actorId: "operator-a" }, "again", binding.interaction), error);
    assert.deepEqual(await service.submitAuthorized({ actorId: "operator-b" }, "again", binding.interaction), { kind: "forbidden" });
  }
  assert.deepEqual(await actionsOver(incidentBinding("again")).submitAuthorized({ actorId: "operator-a" }, "again", cancellationBinding("again").interaction), { kind: "conflict" });
});

test("a cancellation of an instance that is not registered tells whether it was deleted", async () => {
  const cancel = (processInstanceId: string) => actionsOver(null).submitAuthorized({ actorId: "operator-a" }, "cancel", { kind: "cancelInstance", processInstanceId });
  await assert.rejects(cancel("incident-instance"), error);
  assert.deepEqual(await cancel("mistyped"), { kind: "notFound" });
});

test("the engine is not asked for a deleted instance, which it may still know", async () => {
  const asked: string[] = [];
  const instances = new InstanceWithoutRecord({
    engine: { instanceStart: async (id) => { asked.push(id); return { status: "notCommitted" }; } }, population: { look: fails("no look is needed") }, refuseDeleted, sharedForMs: 1,
  });
  for (let times = 0; times < 2; times += 1) await assert.rejects(instances.ask("incident-instance"), error);
  assert.equal(await instances.ask("mistyped"), "none");
  assert.deepEqual(asked, ["mistyped"]);
});

test("the last page of a history closes the registration of its instance, but not of a deleted one", async () => {
  const database = new DatabaseSync(":memory:");
  database.exec(`
    ATTACH ':memory:' AS bpmn_platform;
    CREATE TABLE bpmn_platform.operate_process_instances (process_instance_id, observation, history_read_at_epoch_ms, unknown_to_engine_since_epoch_ms);
  `);
  const ids = ["active", "closed", "deleted"];
  for (const id of ids) database.prepare("INSERT INTO bpmn_platform.operate_process_instances VALUES (?, ?, 1, NULL)").run(Buffer.from(id), id);
  const session = { query: async ({ text, values }: PostgresqlQuery) => database.prepare(text).run({ $1: values![0] as Uint8Array }) } as unknown as PostgresqlSession;
  for (const id of ids) await closeFinishedRegistration(session, id);
  const stored = database.prepare("SELECT observation, history_read_at_epoch_ms AS readAt FROM bpmn_platform.operate_process_instances").all().map((row) => [row.observation, row.readAt]);
  assert.deepEqual(stored, [["closed", null], ["closed", null], ["deleted", 1]]);
});

test("every question about one deleted instance is answered with when it was deleted and after how many days", async () => {
  const { reporter: reportInternalFailure, reports: internal } = recordingInternalFailures();
  const common = {
    actors: { resolveActor: () => ({ id: "operator-a", groups: [] }) }, authorization: { decide: () => OperationsAuthorizationDecision.Permitted }, reportInternalFailure,
  };
  const refuse = async () => { throw error; };
  const execution = new ExecutionPublicationHttpRoutes({ ...common, projectedReads: { page: refuse, export: refuse, exportPortion: refuse } });
  const waiting = new InstanceWaitingStepsHttpRoutes({ ...common, read: refuse });
  const incidents = new IncidentHttpRoutes({
    ...common, aggregation: { currentSnapshot: refuse, findIncident: refuse }, mutations: { submitAuthorized: refuse }, audit: { search: refuse }, outbox: { reconcileAll: refuse },
  } as never);
  const history = new OperatorAuditExportHttpRoutes({ ...common, registrations: { getConfirmed: refuse }, exports: { create: fails("nothing is exported") } });
  const { interaction } = incidentBinding("again");
  if (!("incidentId" in interaction)) return assert.fail("an incident has an identity");
  const put = { method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify(interaction) };
  for (const [routes, path, init, subject] of [
    [execution, executionPublicationPath({ processInstanceId: "incident-instance", afterRevision: 0 }), {}, "This Process instance"],
    [execution, executionPublicationExportPath("incident-instance"), {}, "This Process instance"],
    [waiting, instanceWaitingStepsPath("incident-instance"), {}, "This Process instance"],
    [history, operatorAuditExportPath("incident-instance"), {}, "This Process instance"],
    [incidents, incidentDetailPath(interaction.incidentId), {}, "The Process instance"],
    [incidents, incidentActionPath("again"), put, "The Process instance"],
  ] as const) {
    const response = await routes.handle(new Request(`http://platform.example${path}`, init));
    assert.deepEqual([response?.status, await response?.json()], [410, { error: { code: "instanceDeleted", message: `${subject} ${deleted}` } }], path);
  }
  assert.deepEqual(internal, []);
});
