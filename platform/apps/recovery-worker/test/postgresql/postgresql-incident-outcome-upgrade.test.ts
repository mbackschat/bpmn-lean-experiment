/** Migrations 0023 to 0029 over a database whose actions an earlier worker left open: what the engine's refusal then makes of them, and a release and a cancellation beside them. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import {
  IncidentActionAuditOutboxService,
  IncidentMutationDeliveryMode,
  IncidentMutationService,
  PostgresqlIncidentActionRepository,
  PostgresqlIncidentAuditRecoveryStep,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";

import { cancellationBinding, heldStepBinding, incidentAudit, incidentBinding } from "../../../../modules/operate/test/support/incident-action-repository-contract.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));

if (baseUrl === undefined) {
  test("the upgrade of open incident actions requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_incident_outcome_upgrade_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections: 4, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "incident-outcome-upgrade-admin");
  const runtime = connect(connectionString, "incident-outcome-upgrade");

  const migrateTo = async (epoch: number) => {
    const prefix = await mkdtemp(join(tmpdir(), "incident-outcome-upgrade-prefix-"));
    try {
      for (const directory of migrationDirectories) for (const name of await readdir(directory)) {
        if (Number(name.slice(0, 4)) <= epoch) await copyFile(join(directory, name), join(prefix, name));
      }
      await runPostgresqlMigrations({ connectionString, migrationDirectories: [prefix] });
    } finally { await rm(prefix, { recursive: true, force: true }); }
    if (epoch > 22) assert.deepEqual((await runtime.query({ text: "SELECT epoch FROM bpmn_platform_meta.schema_epoch" })).rows, [{ epoch }]);
  };

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    await migrateTo(22);
  });

  after(async () => {
    try { await runtime.close(); } finally {
      try { await admin.query({ text: `DROP DATABASE IF EXISTS "${databaseName}" WITH (FORCE)` }); }
      finally { await admin.close(); }
    }
  });

  test("an action left open before the upgrade keeps its state and ends as unknown once the engine refuses it", async () => {
    const actions = new PostgresqlIncidentActionRepository(runtime);
    const sink = new PostgresqlIncidentAuditRepository(runtime);
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const auditStep = new PostgresqlIncidentAuditRecoveryStep({ source: actions, sink });
    const deliver = async (): Promise<void> => {
      const prepared = await auditStep.prepare(new TextEncoder().encode("stream"), 100);
      await runtime.transaction(prepared.apply);
    };

    // The present repositories write the earlier rows, so the columns they fill stand here while they write.
    const heldStepColumns = async (change: "ADD COLUMN held_step_life bytea, ADD COLUMN held_step_number bigint" | "DROP COLUMN held_step_life, DROP COLUMN held_step_number") => {
      for (const table of ["operate_incident_actions", "audit_incident_events"]) await runtime.query({ text: `ALTER TABLE bpmn_platform.${table} ${change}` });
    };
    await heldStepColumns("ADD COLUMN held_step_life bytea, ADD COLUMN held_step_number bigint");

    const uncertain = incidentBinding("uncertain-before", "operator-a", 1);
    const sending = incidentBinding("sending-before", "operator-a", 2);
    const unsent = incidentBinding("unsent-before", "operator-a", 3);
    for (const binding of [uncertain, sending, unsent]) await actions.reserve(binding, incidentAudit(binding, "reserved"));
    for (const binding of [uncertain, sending]) await actions.beginSubmission(binding.actionId, binding);
    const indeterminate = { state: "indeterminate", actionId: uncertain.actionId, interaction: uncertain.interaction } as const;
    await actions.recordOutcome(uncertain, indeterminate, incidentAudit(uncertain, "indeterminate"));
    await deliver();
    const unknown = { ...indeterminate, state: "outcomeUnknown" } as const;
    await assert.rejects(
      runtime.query({
        text: "UPDATE bpmn_platform.operate_incident_actions SET state = 'outcomeUnknown', result_json = $1 WHERE state = 'indeterminate'",
        values: [JSON.stringify(unknown)],
      }),
      "the store before the upgrade knows no such outcome",
    );

    const auditBefore = await sink.search({ limit: 100 });
    await heldStepColumns("DROP COLUMN held_step_life, DROP COLUMN held_step_number");
    const stored = async () => (await runtime.query({ text: "SELECT * FROM bpmn_platform.operate_incident_actions ORDER BY action_id" })).rows;
    const storedBefore = await stored();
    await migrateTo(28);
    assert.deepEqual(await stored(), storedBefore.map((row) => ({ ...row, held_step_life: null, held_step_number: null })));
    assert.deepEqual(await sink.search({ limit: 100 }), auditBefore);

    const mutations = new IncidentMutationService({
      reportFailure: () => undefined,
      aggregation: {
        publishedSubject: async () => assert.fail("recovery looks for no subject"),
        registration: async () => assert.fail("recovery asks for no registration"),
      },
      repository: actions,
      gateway: {
        submitIncidentOperation: async ({ stimulus: { commandId } }) => ({ kind: "semantic", commandId, outcome: "rejected", code: "incident-generation-stale" }),
        releaseHeldStep: async () => assert.fail("an incident is no held step"),
        cancelInstance: async () => assert.fail("an incident is not cancelled as an instance"),
      },
      outbox: new IncidentActionAuditOutboxService(actions, sink),
      auditEvents: { create: (seed) => ({ ...structuredClone(seed), eventId: `after-${seed.actionId}`, recordedAt: "2026-08-18T00:00:00.000Z" }) },
      recovery: actions,
      deliveryMode: IncidentMutationDeliveryMode.BackgroundRecovery,
    });
    for (const { actionId } of [uncertain, sending, unsent]) {
      let step = await mutations.prepareRecoveryCandidate(actionId, { deadlineEpochMs: Date.now() + 5_000 });
      if (step.kind === "submission") {
        await runtime.transaction(step.apply);
        step = await step.continue();
      }
      if (step.kind !== "complete") assert.fail(`${actionId}: ${step.kind}`);
      await runtime.transaction(step.apply);
    }
    await deliver();
    assert.deepEqual((await actions.get(uncertain.actionId))?.result, unknown);
    assert.deepEqual(
      (await sink.search({ limit: 100 })).map(({ event }) => [event.actionId, "incidentId" in event ? event.incidentId.generation : null, event.outcome]),
      [
        ["uncertain-before", 1, "reserved"],
        ["sending-before", 2, "reserved"],
        ["unsent-before", 3, "reserved"],
        ["uncertain-before", 1, "indeterminate"],
        ["uncertain-before", 1, "outcomeUnknown"],
        ["sending-before", 2, "outcomeUnknown"],
        ["unsent-before", 3, "rejected"],
      ],
    );
    assert.deepEqual(await actions.listReconciliableActionIds((error) => { throw error; }), []);

    const release = heldStepBinding("release-after");
    await actions.reserve(release, incidentAudit(release, "reserved"));
    await deliver();
    assert.deepEqual((await actions.get(release.actionId))?.binding, release);
    assert.deepEqual((await sink.search({ actionKind: "releaseHeldStep", limit: 100 })).map(({ event }) => event), [incidentAudit(release, "reserved")]);

    const actionsBefore = await stored();
    const eventsBefore = await sink.search({ limit: 100 });
    await migrateTo(29);
    assert.deepEqual(await stored(), actionsBefore);
    assert.deepEqual(await sink.search({ limit: 100 }), eventsBefore);
    const cancellation = cancellationBinding("cancellation-after");
    await actions.reserve(cancellation, incidentAudit(cancellation, "reserved"));
    await deliver();
    assert.deepEqual((await actions.get(cancellation.actionId))?.binding, cancellation);
    assert.deepEqual((await sink.search({ actionKind: "cancelInstance", limit: 100 })).map(({ event }) => event), [incidentAudit(cancellation, "reserved")]);
    for (const [kind, table, damage] of [
      ["releaseHeldStep", "operate_incident_actions", "incident_generation = 1"],
      ["releaseHeldStep", "operate_incident_actions", "held_step_number = NULL"],
      ["releaseHeldStep", "audit_incident_events", "held_step_life = NULL"],
      ["releaseHeldStep", "audit_incident_events", "action_kind = 'retryIncident'"],
      ["releaseHeldStep", "audit_incident_events", "incident_element_id = NULL"],
      ["cancelInstance", "operate_incident_actions", "incident_activation = 1"],
      ["cancelInstance", "audit_incident_events", "action_kind = 'retryIncident'"],
    ]) {
      await assert.rejects(runtime.query({ text: `UPDATE bpmn_platform.${table} SET ${damage} WHERE action_kind = '${kind}'` }), { code: "23514" }, `${kind}: ${damage}`);
    }
  });
}
