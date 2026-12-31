/** The backup guide's repairs of a single record on a real database, where the recovery Worker's steps go on after each of them. */
import { after, before, test } from "node:test";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import {
  DefinitionsRecoveryFamily, PostgresqlDefinitionRepository, PostgresqlDefinitionScheduleRepository, PostgresqlDefinitionTimerStartRepository,
  PostgresqlDefinitionsRecoveryCandidateSource, PostgresqlEngineRegistrationRecoveryStep, PostgresqlTimerStartRecoveryStep,
} from "@bpmn-lean/platform-definitions";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { registerSingleRecordRepairContract } from "../support/single-record-repair-contract.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the repairs of a single record require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "single-record-repair");
  const { runtime } = database;
  before(async () => {
    await database.create();
    await database.migrate();
  });
  after(async () => { await database.drop(); });

  registerSingleRecordRepairContract("PostgreSQL", ["index and table"], ["process_id"], async () => {
    await runtime.query({ text: "TRUNCATE bpmn_platform.definition_versions, bpmn_platform.definition_version_heads, bpmn_platform.exact_artifacts CASCADE" });
    const artifacts = new PostgresqlExactArtifactStore(runtime);
    const candidates = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);
    return {
      artifacts, unreadableText: "decode('ff', 'hex')",
      definitions: new PostgresqlDefinitionRepository(runtime),
      timers: new PostgresqlDefinitionTimerStartRepository(runtime),
      schedules: new PostgresqlDefinitionScheduleRepository(runtime),
      damage: async ({ table, column, processId, version }) => {
        await runtime.transaction(async (session) => {
          await session.query({ text: "SET LOCAL session_replication_role = replica" });
          await session.query({ text: `UPDATE bpmn_platform.${table} SET ${column} = set_byte(${column}, 0, 255) WHERE process_id = $1 AND version = $2`, values: [Buffer.from(processId), version] });
        });
      },
      run: async (statement) => (await runtime.query({ text: statement })).rows,
      round: async ({ timers, engine }, reportFailure) => {
        for (const [family, step] of [
          [DefinitionsRecoveryFamily.EngineRegistration, new PostgresqlEngineRegistrationRecoveryStep({ runtime, artifacts, registrar: engine })],
          [DefinitionsRecoveryFamily.TimerStart, new PostgresqlTimerStartRecoveryStep(timers)],
        ] as const) {
          for (const key of await candidates.listCandidateKeys(family, 100)) {
            try {
              const prepared = await step.prepare(key);
              if ("cause" in prepared && prepared.cause !== null) reportFailure(prepared.cause.error);
              const apply = "apply" in prepared ? prepared.apply : undefined;
              if (apply !== undefined) await runtime.transaction(async (session) => { await apply(session); });
            } catch (error: unknown) {
              reportFailure(error);
            }
          }
        }
      },
      close: async () => undefined,
    };
  });
}
