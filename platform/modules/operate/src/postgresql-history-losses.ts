import { maximumCountedHistories } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import type { HistoryLossesReading } from "./history-losses-http-routes.js";

/**
 * Counts, each up to `maximumCountedHistories` and over an index that holds nothing else, the histories with a gap and the
 * ones last read whole more than `atRiskAfterMs` ago. So a request costs little in every installation, and nothing where
 * the recovery Workers keep up.
 */
export async function readPostgresqlHistoryLosses(session: PostgresqlSession, atRiskAfterMs: number): Promise<HistoryLossesReading> {
  const { rows: [row] } = await session.query({
    text: `
      WITH late AS (
        SELECT history_read_at_epoch_ms AS read_at
        FROM bpmn_platform.operate_process_instances
        WHERE history_read_at_epoch_ms < floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint - $1::bigint
        ORDER BY history_read_at_epoch_ms
        LIMIT ${maximumCountedHistories}
      )
      SELECT
        (SELECT count(*) FROM (
          SELECT 1 FROM bpmn_platform.operate_flow_node_occurrence_publications WHERE status = 'lost' LIMIT ${maximumCountedHistories}
        ) AS lost)::text AS with_gap,
        (SELECT count(*) FROM late)::text AS at_risk,
        (SELECT min(read_at) FROM late)::text AS oldest_read_at
    `,
    values: [atRiskAfterMs],
  });
  if (row === undefined) throw new Error("the history losses have no answer");
  const oldest = row.oldest_read_at === null ? 0 : count(row.oldest_read_at);
  return { withGap: count(row.with_gap), atRisk: { instances: count(row.at_risk), oldestReadAtEpochMs: oldest === 0 ? null : oldest } };
}

function count(value: unknown): number {
  const parsed = typeof value === "string" ? Number(value) : Number.NaN;
  if (!Number.isSafeInteger(parsed) || parsed < 0) throw new TypeError("a count of the history losses is no number");
  return parsed;
}
