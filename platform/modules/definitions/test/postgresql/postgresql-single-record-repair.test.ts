/** The backup guide's repairs of a single record on a real database, where the recovery Worker's steps go on after each of them. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import {
  DefinitionsRecoveryFamily, PostgresqlDefinitionRepository, PostgresqlDefinitionScheduleRepository, PostgresqlDefinitionTimerStartRepository,
  PostgresqlDefinitionsRecoveryCandidateSource, PostgresqlEngineRegistrationRecoveryStep, PostgresqlTimerStartRecoveryStep,
} from "@bpmn-lean/platform-definitions";

import { damagedRecordsQuery } from "../../../../../scripts/backup-guide-commands.ts";
import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { registerSingleRecordRepairContract } from "../support/single-record-repair-contract.ts";

/** A number that a version can have: the table takes no other. */
const lostVersion = 130;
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

  registerSingleRecordRepairContract("PostgreSQL", { places: ["index", "index and table"], lostVersion }, async () => {
    await runtime.query({ text: "TRUNCATE bpmn_platform.definition_versions, bpmn_platform.definition_version_heads, bpmn_platform.exact_artifacts CASCADE" });
    const artifacts = new PostgresqlExactArtifactStore(runtime);
    const candidates = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);
    return {
      artifacts, query: damagedRecordsQuery.shared, unreadableText: "decode('ff', 'hex')",
      definitions: new PostgresqlDefinitionRepository(runtime),
      timers: new PostgresqlDefinitionTimerStartRepository(runtime),
      schedules: new PostgresqlDefinitionScheduleRepository(runtime),
      damage: async ({ table, column, processId, version, byte = 0xff }, place) => {
        await runtime.transaction(async (session) => {
          await session.query({ text: "SET LOCAL session_replication_role = replica" });
          const values = [Buffer.from(processId), version];
          if (place !== "index") {
            const to = column === "version" ? String(byte === 0xff ? lostVersion : byte) : `set_byte(${column}, 0, ${String(byte)})`;
            await session.query({ text: `UPDATE bpmn_platform.${table} SET ${column} = ${to} WHERE process_id = $1 AND version = $2`, values });
            return;
          }
          // No statement damages an index. While it counts as one that is still being built, the row is stored anew without an entry there.
          const keepIndexes = async (areKept: boolean) => await session.query({ text: `UPDATE pg_index SET indisready = ${String(areKept)} WHERE indrelid = 'bpmn_platform.${table}'::regclass` });
          for (const setting of ["enable_indexscan", "enable_indexonlyscan", "enable_bitmapscan"]) await session.query({ text: `SET LOCAL ${setting} = off` });
          await keepIndexes(false);
          for (const [from, to] of [[version, version + 1_000], [version + 1_000, version]]) {
            await session.query({ text: `UPDATE bpmn_platform.${table} SET version = $3 WHERE process_id = $1 AND version = $2`, values: [Buffer.from(processId), from, to] });
          }
          await keepIndexes(true);
          const found = async () => (await session.query({ text: `SELECT 1 FROM bpmn_platform.${table} WHERE process_id = $1 AND version = $2`, values })).rows.length;
          assert.equal(await found(), 1, "the record is whole");
          await session.query({ text: "SET LOCAL enable_indexscan = on" });
          await session.query({ text: "SET LOCAL enable_seqscan = off" });
          assert.equal(await found(), 0, "the index does not know it");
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
