/**
 * Registrations as a release of an earlier migration stored them. The repositories of today may name tables and columns that were not there: no
 * server ever meets an older schema, since every process is stopped before the migrations run and a server refuses an epoch that is not its own.
 */
import { decodePublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import type { ConfirmedProcessWorkPublication } from "@bpmn-lean/platform-work";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

/** Registers each of `publications` with both modules, in the columns that these tables have had since they count their instances (migrations 0007 and 0008). */
export async function registerAsBefore(runtime: PostgresqlRuntime, ...publications: readonly ConfirmedProcessWorkPublication[]): Promise<void> {
  for (const { instance, locator } of publications) {
    const [id, json, { definition }] = [Buffer.from(instance.processInstanceId), JSON.stringify(decodePublicProcessInstanceIdentity(instance)), instance];
    await runtime.transaction(async (session) => {
      await session.query({ text: "UPDATE bpmn_platform.work_snapshot_control SET population_head = population_head + 1" });
      await session.query({ text: "UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = population_head + 1" });
      await session.query({
        text: `
          INSERT INTO bpmn_platform.work_processes (process_instance_id, public_instance_json, work_locator, observation, population_ordinal)
          SELECT $1, $2, $3, 'indeterminate', population_head FROM bpmn_platform.work_snapshot_control
        `,
        values: [id, json, Buffer.from(locator)],
      });
      await session.query({
        text: `
          INSERT INTO bpmn_platform.operate_process_instances (
            process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal
          )
          SELECT $1, $2, $3, $4, $5, $6, 'active', population_head FROM bpmn_platform.operate_incident_snapshot_control
        `,
        values: [id, Buffer.from(definition.processId), definition.version, definition.source.sha256, json, Buffer.from(locator)],
      });
    });
  }
}
