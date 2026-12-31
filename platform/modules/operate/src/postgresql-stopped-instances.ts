import { maximumNamedStoppedInstances, searchedStoppedInstances } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import type { StoppedInstancesReading } from "./stopped-instances-http-routes.js";
import { storedStoppedInstance } from "./stopped-instance-row.js";

/**
 * Counts the stopped instances from the sums of the step statistics, which hold each of them, and searches the newest
 * instances of the versions that have one for their names. No index holds the stopped instances alone, so the search is
 * bounded over all these versions together, and each version gets an equal part. Without a stopped instance nothing is searched.
 * The reason is read from the end of the canonical text, where its key sorts, since a text of the instance may hold a character
 * that PostgreSQL's JSON functions refuse.
 */
export async function readPostgresqlStoppedInstances(session: PostgresqlSession): Promise<StoppedInstancesReading> {
  const { rows } = await session.query({
    text: `
      WITH concerned AS MATERIALIZED (
        SELECT process_id, definition_version, source_sha256, stopped_by_engine + ended_outside_engine + stopped_unknown AS stopped
        FROM bpmn_platform.operate_step_population_totals
        WHERE stopped_by_engine + ended_outside_engine + stopped_unknown > 0
      ), named AS (
        SELECT process.public_identity_json, process.ordinal,
          coalesce(execution.current_stopped, 'endedOutsideEngine') AS stopped,
          substring(right(execution.current_json, 120) FROM '"stopReason":"([A-Za-z]+)","stopped":"[A-Za-z]+"[}]$') AS stop_reason
        FROM concerned
        CROSS JOIN LATERAL (
          SELECT process_instance_id, public_identity_json, ordinal
          FROM bpmn_platform.operate_process_instances
          WHERE process_id = concerned.process_id AND definition_version = concerned.definition_version AND source_sha256 = concerned.source_sha256
          ORDER BY ordinal DESC
          LIMIT (SELECT greatest(1, $1::bigint / greatest(count(*), 1)) FROM concerned)
        ) AS process
        JOIN bpmn_platform.operate_execution_publications AS execution USING (process_instance_id)
        WHERE execution.current_stopped IS NOT NULL OR execution.status = 'endedOutside'
        ORDER BY process.ordinal DESC
        LIMIT $2
      )
      SELECT (SELECT coalesce(sum(stopped), 0) FROM concerned)::text AS stopped_count, public_identity_json, stopped, stop_reason
      FROM (SELECT 1) AS always LEFT JOIN named ON true
      ORDER BY ordinal DESC
    `,
    values: [searchedStoppedInstances, maximumNamedStoppedInstances],
  });
  const count = Number(rows[0]?.stopped_count);
  if (!Number.isSafeInteger(count) || count < 0) throw new TypeError("the count of the stopped instances is no number");
  const named = rows.flatMap((row) => row.public_identity_json === null ? []
    : [storedStoppedInstance(row.public_identity_json, row.stopped, row.stop_reason)]);
  // The sums follow a stop in the same transaction, except where the steps of the instance are not read to its end yet.
  return { count: Math.max(count, named.length), named };
}
