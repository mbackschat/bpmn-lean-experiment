import { fileURLToPath } from "node:url";

import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  runPostgresqlMigrations,
} from "@bpmn-lean/platform-postgresql-runtime/migrations";

import { emptyReadings } from "../../../../foundation/recovery-runtime/test/support/stored-reading.ts";

export function createOperateTestRuntime(
  connectionString: string,
  applicationName: string,
  maxConnections = 12,
): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName,
    maxConnections,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 4_000,
    statementTimeoutMs: 4_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 4_000,
  });
}

export async function migrateOperateDatabase(connectionString: string): Promise<void> {
  await runPostgresqlMigrations({
    connectionString,
    migrationDirectories: [
      fileURLToPath(
        new URL(
          "../../../../foundation/artifact-store/migrations",
          import.meta.url,
        ),
      ),
      fileURLToPath(new URL("../../../definitions/migrations", import.meta.url)),
      fileURLToPath(new URL("../../migrations", import.meta.url)),
      fileURLToPath(new URL("../../../work/migrations", import.meta.url)),
      fileURLToPath(new URL("../../../../foundation/audit/migrations", import.meta.url)),
      fileURLToPath(
        new URL("../../../../foundation/recovery-runtime/migrations", import.meta.url),
      ),
    ],
  });
}

export async function resetOperateDatabase(
  runtime: PostgresqlRuntime,
): Promise<void> {
  await runtime.query({ text: emptyReadings });
  await runtime.query({
    text: `
      TRUNCATE
        bpmn_platform.operate_incident_snapshot_control,
        bpmn_platform.operate_step_contributions,
        bpmn_platform.operate_step_population_totals,
        bpmn_platform.operate_step_totals,
        bpmn_platform.operate_flow_node_occurrences,
        bpmn_platform.operate_flow_node_occurrence_batches,
        bpmn_platform.operate_flow_node_occurrence_publications,
        bpmn_platform.operate_execution_publication_records,
        bpmn_platform.operate_execution_publication_batches,
        bpmn_platform.operate_engine_population,
        bpmn_platform.operate_instance_search,
        bpmn_platform.operate_unrecorded_instances,
        bpmn_platform.operate_short_instance_search,
        bpmn_platform.operate_unrecorded_deployments,
        bpmn_platform.operate_taken_up_instances,
        bpmn_platform.operate_released_instance_watch,
        bpmn_platform.operate_released_instances,
        bpmn_platform.operate_instance_releases,
        bpmn_platform.operate_execution_history_gaps,
        bpmn_platform.operate_execution_publications,
        bpmn_platform.operate_incident_action_audit_outbox,
        bpmn_platform.operate_incident_actions,
        bpmn_platform.operate_sent_commands,
        bpmn_platform.operate_business_keys,
        bpmn_platform.operate_reading_wishes,
        bpmn_platform.operate_history_faults,
        bpmn_platform.operate_history_deletion_held_back,
        bpmn_platform.operate_process_instances
      RESTART IDENTITY
    `,
  });
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.operate_incident_snapshot_control (
        singleton, population_head
      ) VALUES (true, 0);

      UPDATE bpmn_platform.operate_incident_action_audit_source_head
      SET head = 0
      WHERE singleton = true
    `,
  });
}
