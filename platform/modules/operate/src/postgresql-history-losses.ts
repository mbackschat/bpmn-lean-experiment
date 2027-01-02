import { maximumCountedHistories, maximumNamedHistories } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { namedInstanceSql, readHistoryInstances, readNamedInstances } from "./history-instances.js";
import type { HistoryLossesReading } from "./history-losses-http-routes.js";
import { historyFaultsTable } from "./postgresql-instance-history-state.js";

/** Without the action history, which this module does not keep. */
type InstanceHistoryLosses = Pick<HistoryLossesReading, "withGap"> & Readonly<{ recovery: Omit<NonNullable<HistoryLossesReading["recovery"]>, "actionHistory"> }>;

const processes = "bpmn_platform.operate_process_instances";
const gaps = "bpmn_platform.operate_execution_history_gaps";

/**
 * Counts, each up to `maximumCountedHistories` and over an index that holds nothing else, the histories with a gap, the ones
 * given up and the ones last read whole more than `atRiskAfterMs` ago. So a request costs
 * little in every installation, and nothing where the recovery Workers keep up. An instance with several gaps counts once,
 * by its last one, and so does one whose execution and steps were both given up. Where only the steps were, the execution is
 * still read, so it can be at risk as well.
 */
export async function readPostgresqlHistoryLosses(session: PostgresqlSession, atRiskAfterMs: number): Promise<InstanceHistoryLosses> {
  const { rows: [row] } = await session.query({
    text: `
      WITH with_gap AS (
        SELECT process_instance_id, noticed_at_epoch_ms AS place
        FROM ${gaps} AS gap
        WHERE NOT EXISTS (
          SELECT 1 FROM ${gaps} AS later
          WHERE later.process_instance_id = gap.process_instance_id AND later.after_revision > gap.after_revision
        ) AND NOT EXISTS (
          SELECT 1 FROM ${processes} AS gone WHERE gone.process_instance_id = gap.process_instance_id AND gone.observation = 'deleted'
        )
        ORDER BY noticed_at_epoch_ms DESC
        LIMIT ${maximumCountedHistories}
      ), refused AS (
        SELECT process_instance_id, population_ordinal AS place
        FROM (SELECT DISTINCT process_instance_id FROM ${historyFaultsTable} LIMIT ${maximumCountedHistories}) AS fault
        JOIN ${processes} AS process USING (process_instance_id)
        WHERE process.observation <> 'deleted' AND NOT EXISTS (
          SELECT 1 FROM bpmn_platform.operate_execution_publications AS execution
          WHERE execution.process_instance_id = fault.process_instance_id AND execution.status = 'released'
        )
        LIMIT ${maximumCountedHistories}
      ), late AS (
        SELECT history_read_at_epoch_ms AS read_at
        FROM ${processes} AS process
        WHERE history_read_at_epoch_ms < floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint - $1::bigint
          AND unknown_to_engine_since_epoch_ms IS NULL
          AND NOT EXISTS (SELECT 1 FROM ${historyFaultsTable} AS fault WHERE fault.process_instance_id = process.process_instance_id AND fault.part = 'execution')
        ORDER BY history_read_at_epoch_ms
        LIMIT ${maximumCountedHistories}
      )
      SELECT
        ${countedAndNamed("with_gap")},
        ${countedAndNamed("refused")},
        (SELECT count(*) FROM late)::text AS at_risk,
        (SELECT min(read_at) FROM late)::text AS oldest_read_at
    `,
    values: [atRiskAfterMs],
  });
  if (row === undefined) throw new Error("the history losses have no answer");
  const oldest = row.oldest_read_at === null ? 0 : count(row.oldest_read_at);
  return {
    withGap: readHistoryInstances(count(row.with_gap), readNamedInstances(row.first_with_gap)),
    recovery: {
      atRisk: { instances: count(row.at_risk), oldestReadAtEpochMs: oldest === 0 ? null : oldest },
      givenUp: readHistoryInstances(count(row.refused), readNamedInstances(row.first_refused)),
    },
  };
}

/** Those without a record are named as well, since they are counted. */
function countedAndNamed(listed: string): string {
  return `(SELECT count(*) FROM ${listed})::text AS ${listed}, ARRAY(
          SELECT ${namedInstanceSql(listed, "process")}
          FROM ${listed} LEFT JOIN ${processes} AS process USING (process_instance_id)
          ORDER BY ${listed}.place DESC, process.population_ordinal DESC
          LIMIT ${maximumNamedHistories}
        ) AS first_${listed}`;
}

function count(value: unknown): number {
  const parsed = typeof value === "string" ? Number(value) : Number.NaN;
  if (!Number.isSafeInteger(parsed) || parsed < 0) throw new TypeError("a count of the history losses is no number");
  return parsed;
}
