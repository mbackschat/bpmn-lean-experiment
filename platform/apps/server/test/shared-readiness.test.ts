import assert from "node:assert/strict";
import { test } from "node:test";

import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  checkSharedPlatformServerReadiness,
} from "@bpmn-lean/platform-server";
import type {
  PostgresqlQuery,
  PostgresqlQueryResult,
  PostgresqlRow,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

test("proves only PostgreSQL 18, the epoch of this version, and engine connectivity", async () => {
  const statements: string[] = [];
  let engineChecks = 0;
  await checkSharedPlatformServerReadiness({
    runtime: {
      query: readinessQuery((text) => {
        statements.push(text);
        return { server_major: 18, epoch_rows: 1, schema_epoch: platformSchemaEpoch };
      }),
    },
    engineRuntime: {
      ensureConnected: async () => {
        engineChecks += 1;
      },
    },
  });

  assert.equal(statements.length, 1);
  assert.doesNotMatch(statements[0]!, /count\([^)]*(?:process|lease|generation|outbox)/iu);
  assert.doesNotMatch(statements[0]!, /recovery_leases|work_processes|operate_process_instances/iu);
  assert.equal(engineChecks, 1);
});

test("refuses the wrong PostgreSQL major or schema epoch before engine readiness, and says which", async () => {
  for (const [row, diagnosis] of [
    [{ server_major: 17, epoch_rows: 1, schema_epoch: platformSchemaEpoch }, FailureDiagnosis.SharedDatabaseVersion],
    [{ server_major: 17, epoch_rows: 1, schema_epoch: 18 }, FailureDiagnosis.SharedDatabaseVersion],
    [{ server_major: 18, epoch_rows: 0, schema_epoch: null }, FailureDiagnosis.SharedDatabaseSchema],
    [{ server_major: 18, epoch_rows: 2, schema_epoch: platformSchemaEpoch }, FailureDiagnosis.SharedDatabaseSchema],
    [{ server_major: 18, epoch_rows: 1, schema_epoch: 18 }, FailureDiagnosis.SharedDatabaseSchema],
    [{ server_major: 18, epoch_rows: 1, schema_epoch: 24 }, FailureDiagnosis.SharedDatabaseSchema],
  ] as const) {
    let engineChecks = 0;
    await assert.rejects(checkSharedPlatformServerReadiness({
      runtime: {
        query: readinessQuery(() => row),
      },
      engineRuntime: {
        ensureConnected: async () => {
          engineChecks += 1;
        },
      },
    }), diagnosed(diagnosis));
    assert.equal(engineChecks, 0);
  }
});

test("says whether the database or the engine did not answer, and keeps the cause", async () => {
  const cause = Object.assign(new Error("no relation"), { code: "42P01" });
  const ready = readinessQuery(() => ({ server_major: 18, epoch_rows: 1, schema_epoch: platformSchemaEpoch }));
  const refuse = async (): Promise<never> => { throw cause; };
  await assert.rejects(checkSharedPlatformServerReadiness({
    runtime: { query: refuse },
    engineRuntime: { ensureConnected: async () => assert.fail("the engine must not be asked") },
  }), diagnosed(FailureDiagnosis.SharedDatabaseUnanswered, cause));
  await assert.rejects(checkSharedPlatformServerReadiness({
    runtime: { query: ready },
    engineRuntime: { ensureConnected: refuse },
  }), diagnosed(FailureDiagnosis.EngineConnection, cause));
});

test("no diagnosis names a path", () => {
  for (const text of Object.values(FailureDiagnosis)) assert.doesNotMatch(text, /[/\\]|\.sqlite/u);
});

function diagnosed(diagnosis: FailureDiagnosis, cause?: unknown): (error: unknown) => true {
  return (error) => {
    assert.ok(error instanceof DiagnosedFailure);
    assert.deepEqual([error.diagnosis, error.cause], [diagnosis, cause]);
    return true;
  };
}

function readinessQuery(
  row: (text: string) => PostgresqlRow,
): Pick<PostgresqlSession, "query">["query"] {
  return async <ResultRow extends PostgresqlRow = PostgresqlRow>(
    { text }: PostgresqlQuery,
  ): Promise<PostgresqlQueryResult<ResultRow>> => ({
    rows: [row(text) as ResultRow],
    rowCount: 1,
  });
}
