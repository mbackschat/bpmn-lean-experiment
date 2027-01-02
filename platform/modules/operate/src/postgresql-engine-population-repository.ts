import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import type { EnginePopulationRepository, KnownEnginePopulation } from "./engine-population.js";
import { enginePopulationColumns, readEnginePopulationRow, replacedEnginePopulationSql, storedEnginePopulation } from "./engine-population-storage.js";

const table = "bpmn_platform.operate_engine_population";

/** After how long the recovery Workers look for the engine again. */
const lookEveryMs = 600_000;

/** Finds a row while no look was answered in the last ten minutes. A time ahead of the clock counts as none, or a clock put back would stop the looks. */
export const enginePopulationDueSql = `
  SELECT 1 WHERE NOT EXISTS (
    SELECT 1 FROM ${table}
    WHERE looked_at_epoch_ms BETWEEN floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint - ${lookEveryMs}
      AND floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint
  )
`;

/** The engine as the last look left it, and the time. Until the transaction ends no look can write another finding. */
export async function lockEnginePopulation(session: Pick<PostgresqlSession, "query">): Promise<Readonly<{ known: KnownEnginePopulation | null; nowEpochMs: number }>> {
  const { rows: [row] } = await session.query({
    text: `SELECT revision, ${enginePopulationColumns}, floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint::text AS now_epoch_ms FROM ${table} FOR SHARE`,
  });
  return { known: readEnginePopulationRow(row).known, nowEpochMs: Number(row?.now_epoch_ms ?? 0) };
}

/** The shared store's row of the engine it belongs to, in the time of the database. */
export class PostgresqlEnginePopulationRepository implements EnginePopulationRepository {
  constructor(private readonly runtime: Pick<PostgresqlRuntime, "query" | "databaseClockEpochMs">) {}

  async read(): ReturnType<EnginePopulationRepository["read"]> {
    const nowEpochMs = await this.runtime.databaseClockEpochMs();
    const { rows: [row] } = await this.runtime.query({ text: `SELECT revision, ${enginePopulationColumns} FROM ${table}` });
    return { ...readEnginePopulationRow(row), nowEpochMs };
  }

  async replace(revision: number, known: KnownEnginePopulation | null, lookedAtEpochMs: number): Promise<boolean> {
    const { rowCount } = await this.runtime.query({
      text: `
        INSERT INTO ${table} AS stored (revision, looked_at_epoch_ms, ${enginePopulationColumns})
        VALUES ($1::bigint + 1, $2, $3, $4, $5, $6, $7, $8, $9)
        ON CONFLICT (singleton) DO UPDATE
        SET ${replacedEnginePopulationSql}
        WHERE stored.revision = $1::bigint
      `,
      values: [revision, lookedAtEpochMs, ...storedEnginePopulation(known)],
    });
    return rowCount === 1;
  }
}
