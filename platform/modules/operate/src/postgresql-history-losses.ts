import { maximumCountedHistories, maximumNamedHistories } from "@bpmn-lean/platform-contracts";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { failedItemsSql, isFailedItemSql } from "@bpmn-lean/platform-recovery-runtime";

import type { HistoryInstancesReading, HistoryLossesReading } from "./history-losses-http-routes.js";
import { OperatePostgresqlRecoveryFamily } from "./postgresql-operate-recovery-candidates.js";

const processes = "bpmn_platform.operate_process_instances";
const gaps = "bpmn_platform.operate_execution_history_gaps";
const { CommittedExecution, FlowNodeOccurrence } = OperatePostgresqlRecoveryFamily;
const isExecutionGivenUp = isFailedItemSql(CommittedExecution, "process.process_instance_id");

/**
 * Counts, each up to `maximumCountedHistories` and over an index that holds nothing else, the histories with a gap, the ones
 * given up and the ones last read whole more than `atRiskAfterMs` ago. So a request costs
 * little in every installation, and nothing where the recovery Workers keep up. An instance with several gaps counts once,
 * by its last one, and so does one whose execution and steps were both given up. Where only the steps were, the execution is
 * still read, so it can be at risk as well.
 */
export async function readPostgresqlHistoryLosses(session: PostgresqlSession, atRiskAfterMs: number): Promise<HistoryLossesReading> {
  const { rows: [row] } = await session.query({
    text: `
      WITH with_gap AS (
        SELECT process_instance_id, noticed_at_epoch_ms AS place
        FROM ${gaps} AS gap
        WHERE NOT EXISTS (
          SELECT 1 FROM ${gaps} AS later
          WHERE later.process_instance_id = gap.process_instance_id AND later.after_revision > gap.after_revision
        )
        ORDER BY noticed_at_epoch_ms DESC
        LIMIT ${maximumCountedHistories}
      ), refused AS (
        SELECT process_instance_id, population_ordinal AS place
        FROM (
          (${failedItemsSql(CommittedExecution, maximumCountedHistories)})
          UNION
          (${failedItemsSql(FlowNodeOccurrence, maximumCountedHistories)})
        ) AS failed
        JOIN ${processes} ON process_instance_id = failed.item_key
        WHERE NOT EXISTS (
          SELECT 1 FROM bpmn_platform.operate_execution_publications AS execution
          WHERE execution.process_instance_id = failed.item_key AND execution.status = 'released'
        )
        LIMIT ${maximumCountedHistories}
      ), late AS (
        SELECT history_read_at_epoch_ms AS read_at
        FROM ${processes} AS process
        WHERE history_read_at_epoch_ms < floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint - $1::bigint
          AND unknown_to_engine_since_epoch_ms IS NULL
          AND NOT ${isExecutionGivenUp}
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
    withGap: instances(row.with_gap, row.first_with_gap),
    recovery: {
      atRisk: { instances: count(row.at_risk), oldestReadAtEpochMs: oldest === 0 ? null : oldest },
      givenUp: instances(row.refused, row.first_refused),
    },
  };
}

function countedAndNamed(listed: string): string {
  return `(SELECT count(*) FROM ${listed})::text AS ${listed}, ARRAY(
          SELECT process.public_identity_json
          FROM ${listed} JOIN ${processes} AS process USING (process_instance_id)
          ORDER BY ${listed}.place DESC, process.population_ordinal DESC
          LIMIT ${maximumNamedHistories}
        ) AS first_${listed}`;
}

function instances(counted: unknown, named: unknown): HistoryInstancesReading {
  if (!Array.isArray(named)) throw new TypeError("a list of the history losses is no list");
  return { count: count(counted), first: named.map((identity: unknown) => JSON.parse(String(identity)) as PublicProcessInstanceIdentity) };
}

function count(value: unknown): number {
  const parsed = typeof value === "string" ? Number(value) : Number.NaN;
  if (!Number.isSafeInteger(parsed) || parsed < 0) throw new TypeError("a count of the history losses is no number");
  return parsed;
}
