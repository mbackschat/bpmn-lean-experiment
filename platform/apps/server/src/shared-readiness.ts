import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRow,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

type ReadinessRow = PostgresqlRow & Readonly<{
  server_major: unknown;
  epoch_rows: unknown;
  schema_epoch: unknown;
}>;

export type SharedPlatformServerReadinessOptions = Readonly<{
  runtime: Pick<PostgresqlSession, "query">;
  engineRuntime: Readonly<{ ensureConnected(): Promise<void> }>;
}>;

/** Proves bounded shared API dependencies without inspecting domain populations or backlogs, and diagnoses the one that failed. */
export async function checkSharedPlatformServerReadiness(
  options: SharedPlatformServerReadinessOptions,
): Promise<void> {
  const row = await options.runtime.query<ReadinessRow>({
    text: `
      SELECT
        current_setting('server_version_num')::integer / 10000 AS server_major,
        count(*)::integer AS epoch_rows,
        min(epoch)::integer AS schema_epoch
      FROM bpmn_platform_meta.schema_epoch
    `,
  }).then(({ rows }) => rows[0], diagnose(FailureDiagnosis.SharedDatabaseUnanswered));
  if (decodeInteger(row?.server_major) !== 18) {
    throw new DiagnosedFailure(FailureDiagnosis.SharedDatabaseVersion);
  }
  if (
    decodeInteger(row?.epoch_rows) !== 1 ||
    decodeInteger(row?.schema_epoch) !== platformSchemaEpoch
  ) {
    throw new DiagnosedFailure(FailureDiagnosis.SharedDatabaseSchema);
  }
  await options.engineRuntime.ensureConnected()
    .catch(diagnose(FailureDiagnosis.EngineConnection));
}

function diagnose(diagnosis: FailureDiagnosis): (cause: unknown) => never {
  return (cause) => {
    throw new DiagnosedFailure(diagnosis, { cause });
  };
}

function decodeInteger(value: unknown): number {
  const decoded = typeof value === "string" ? Number(value) : value;
  return Number.isSafeInteger(decoded) ? decoded as number : -1;
}
