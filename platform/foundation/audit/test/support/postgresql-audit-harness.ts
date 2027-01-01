import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import type { AuditDeliveryWait, StoredIncidentAuditEvent } from "@bpmn-lean/platform-audit";
import { incidentAuditSubjectColumns } from "@bpmn-lean/platform-contracts";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";

import type { AuditRepositoryHarness, workItem } from "./audit-repository-contract.ts";

const migrationDirectories = [
  fileURLToPath(new URL("../../../artifact-store/migrations", import.meta.url)),
  fileURLToPath(new URL("../../../../modules/definitions/migrations", import.meta.url)),
  fileURLToPath(new URL("../../../../modules/operate/migrations", import.meta.url)),
  fileURLToPath(new URL("../../../../modules/work/migrations", import.meta.url)),
  fileURLToPath(new URL("../../migrations", import.meta.url)),
  fileURLToPath(new URL("../../../recovery-runtime/migrations", import.meta.url)),
];

export async function migrateAuditDatabase(connectionString: string): Promise<void> {
  await runPostgresqlMigrations({ connectionString, migrationDirectories });
}

/** Runs the migrations that come before the one called `name`. */
async function migrateBefore(connectionString: string, name: string): Promise<void> {
  const files = (await Promise.all(migrationDirectories.map(async (directory) => (await readdir(directory)).map((file) => ({ directory, file }))))).flat();
  const end = files.find(({ file }) => file.includes(`_${name}__`))?.file.slice(0, 4);
  assert.ok(end !== undefined, name);
  const prefix = await mkdtemp(join(tmpdir(), "audit-migrations-"));
  try {
    for (const { directory, file } of files) if (file.slice(0, 4) < end) await copyFile(join(directory, file), join(prefix, file));
    await runPostgresqlMigrations({ connectionString, migrationDirectories: [prefix] });
  } finally {
    await rm(prefix, { recursive: true, force: true });
  }
}

/**
 * A migrated database of its own beside that of `baseUrl`, for a test that changes what others rely on. With `before` it stands where the
 * migration of that name comes next, and `upgrade` runs the rest.
 */
export async function createOwnDatabase(
  baseUrl: string, before?: string,
): Promise<Readonly<{ runtime: PostgresqlRuntime; drop: () => Promise<void>; upgrade: () => Promise<void> }>> {
  const name = `bpmn_audit_${randomUUID().replaceAll("-", "")}`;
  const admin = createTestRuntime(baseUrl);
  await admin.query({ text: `CREATE DATABASE "${name}"` });
  const url = new URL(baseUrl);
  url.pathname = `/${name}`;
  const runtime = createTestRuntime(url.toString());
  const drop = async () => {
    await runtime.close();
    await admin.query({ text: `DROP DATABASE "${name}" WITH (FORCE)` });
    await admin.close();
  };
  try {
    await (before === undefined ? migrateAuditDatabase(url.toString()) : migrateBefore(url.toString(), before));
  } catch (error: unknown) {
    await drop();
    throw error;
  }
  return { runtime, drop, upgrade: async () => { await migrateAuditDatabase(url.toString()); } };
}

export function createTestRuntime(connectionString: string): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName: "bpmn-platform-audit-test",
    maxConnections: 24,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 4_000,
    statementTimeoutMs: 4_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 4_000,
  });
}

export async function createHarness(runtime: PostgresqlRuntime, wait?: AuditDeliveryWait): Promise<AuditRepositoryHarness> {
  await resetDatabase(runtime);
  return {
    work: new PostgresqlAuditRepository(runtime, wait),
    incident: new PostgresqlIncidentAuditRepository(runtime, wait),
    publishWork: async (item) => await publishWork(runtime, item),
    publishIncident: async (item) => await publishIncident(runtime, item),
    ask: async (text) => (await runtime.query({ text })).rows,
    dispose: async () => undefined,
  };
}

/** Every stored part of each stream by its name in the database. */
export const storedStreams = {
  work: {
    source: "bpmn_platform.work_audit_outbox", sourceHead: "bpmn_platform.work_audit_source_head",
    sink: "bpmn_platform.audit_work_events", sinkHead: "bpmn_platform.audit_work_sink_head", sinkOutcome: "action_outcome",
  },
  incident: {
    source: "bpmn_platform.operate_incident_action_audit_outbox", sourceHead: "bpmn_platform.operate_incident_action_audit_source_head",
    sink: "bpmn_platform.audit_incident_events", sinkHead: "bpmn_platform.audit_incident_sink_head", sinkOutcome: "outcome",
  },
} as const;

async function publishWork(
  runtime: PostgresqlRuntime,
  item: ReturnType<typeof workItem>,
): Promise<void> {
  await runtime.transaction(async (session) => {
    await requireAndAdvanceSourceHead(
      session,
      "work_audit_source_head",
      item.ordinal,
      async () => {
        await session.query({
          text: `
            INSERT INTO bpmn_platform.work_audit_outbox (
              ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id
            ) VALUES ($1, $2, $3, $4, $5, false, $6)
          `,
          values: [
            item.ordinal,
            Buffer.from(item.event.eventId),
            Buffer.from(item.event.action.actionId),
            item.event.action.outcome,
            JSON.stringify(item.event),
            Buffer.from(item.event.hostingProcessInstanceId),
          ],
        });
      },
    );
  });
}

async function publishIncident(
  runtime: PostgresqlRuntime,
  item: StoredIncidentAuditEvent,
): Promise<void> {
  await runtime.transaction(async (session) => {
    const event = item.event;
    const subject = incidentAuditSubjectColumns(event);
    const bytes = (value: string | null) => value === null ? null : Buffer.from(value);
    const control = await session.query({
      text: `
        SELECT population_head
        FROM bpmn_platform.operate_incident_snapshot_control
        WHERE singleton = true
        FOR UPDATE
      `,
    });
    const populationHead = Number(control.rows[0]?.population_head);
    assert.equal(Number.isSafeInteger(populationHead) && populationHead >= 0, true);
    const nextPopulationOrdinal = populationHead + 1;
    const inserted = await session.query({
      text: `
        INSERT INTO bpmn_platform.operate_process_instances (
          process_instance_id, process_id, definition_version, source_sha256,
          public_identity_json, process_locator, observation, population_ordinal
        ) VALUES ($1, $2, 1, $3, $4, $5, 'active', $6)
        ON CONFLICT (process_instance_id) DO NOTHING
        RETURNING population_ordinal
      `,
      values: [
        Buffer.from(event.hostingProcessInstanceId),
        Buffer.from("process"),
        "a".repeat(64),
        JSON.stringify({ processInstanceId: event.hostingProcessInstanceId }),
        Buffer.from(`locator:${event.hostingProcessInstanceId}`),
        nextPopulationOrdinal,
      ],
    });
    if (inserted.rowCount === 1) {
      const changed = await session.query({
        text: `
          UPDATE bpmn_platform.operate_incident_snapshot_control
          SET population_head = $1
          WHERE singleton = true AND population_head = $2
        `,
        values: [nextPopulationOrdinal, populationHead],
      });
      assert.equal(changed.rowCount, 1);
    }
    await session.query({
      text: `
        INSERT INTO bpmn_platform.operate_incident_actions (
          action_id, actor_id, hosting_process_instance_id,
          incident_process_instance_id, incident_element_id,
          incident_activation, incident_generation, held_step_life, held_step_number, action_kind,
          binding_json, state, result_json
        ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, '{}', 'reserved', NULL)
      `,
      values: [
        Buffer.from(event.actionId),
        Buffer.from(event.actorId),
        Buffer.from(event.hostingProcessInstanceId),
        bytes(subject.incident_process_instance_id),
        bytes(subject.incident_element_id),
        subject.incident_activation,
        subject.incident_generation,
        bytes(subject.held_step_life),
        subject.held_step_number,
        event.actionKind,
      ],
    });
    await requireAndAdvanceSourceHead(
      session,
      "operate_incident_action_audit_source_head",
      item.ordinal,
      async () => {
        await session.query({
          text: `
            INSERT INTO bpmn_platform.operate_incident_action_audit_outbox (
              ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id
            ) VALUES ($1, $2, $3, $4, $5, false, $6)
          `,
          values: [
            item.ordinal,
            Buffer.from(event.eventId),
            Buffer.from(event.actionId),
            event.outcome,
            JSON.stringify(event),
            Buffer.from(event.hostingProcessInstanceId),
          ],
        });
      },
    );
  });
}

async function requireAndAdvanceSourceHead(
  session: PostgresqlSession,
  table: string,
  ordinal: number,
  insert: () => Promise<void>,
): Promise<void> {
  const head = await session.query<Readonly<Record<string, unknown>> & Readonly<{ head: string }>>({
    text: `SELECT head::text AS head FROM bpmn_platform.${table} WHERE singleton = true FOR UPDATE`,
  });
  assert.equal(Number(head.rows[0]?.head) + 1, ordinal);
  await insert();
  const advanced = await session.query({
    text: `UPDATE bpmn_platform.${table} SET head = $1 WHERE singleton = true AND head = $2`,
    values: [ordinal, ordinal - 1],
  });
  assert.equal(advanced.rowCount, 1);
}

/** Empties both histories, and leaves their checks as the migration does. */
export async function resetDatabase(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({
    text: `
      TRUNCATE
        bpmn_platform.action_history_checks,
        bpmn_platform.action_history_damage,
        bpmn_platform.audit_work_events,
        bpmn_platform.audit_incident_events,
        bpmn_platform.work_audit_outbox,
        bpmn_platform.operate_incident_action_audit_outbox,
        bpmn_platform.operate_incident_actions,
        bpmn_platform.operate_process_instances
      CASCADE
    `,
  });
  await runtime.query({
    text: `
      UPDATE bpmn_platform.audit_work_sink_head SET head = 0 WHERE singleton = true;
      UPDATE bpmn_platform.audit_incident_sink_head SET head = 0 WHERE singleton = true;
      UPDATE bpmn_platform.work_audit_source_head SET head = 0 WHERE singleton = true;
      UPDATE bpmn_platform.operate_incident_action_audit_source_head SET head = 0 WHERE singleton = true;
      INSERT INTO bpmn_platform.action_history_checks (history, began_at_epoch_ms)
      SELECT history, floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint - 86400000 FROM (VALUES ('work'), ('incident')) AS named (history)
    `,
  });
}
