import { maximumNamedStoppedInstances } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { encodeByteText } from "./execution-publication-storage.js";
import { storedKey } from "./postgresql-process-instance-repository.js";
import { stoppedInstancesPage } from "./stopped-instance-row.js";
import type { StoppedInstancesPosition } from "./stopped-instance-row.js";
import type { StoppedInstancesReading } from "./stopped-instances-http-routes.js";

const isKeptSql = `NOT EXISTS (
  SELECT 1 FROM bpmn_platform.operate_process_instances AS gone
  WHERE gone.process_instance_id = operate_execution_publications.process_instance_id AND gone.observation = 'deleted'
)`;

/**
 * Counts the stopped instances and names the ones noticed last, or those before `after`. Both read the index that holds the
 * stopped instances alone (`operate_execution_publications_stop_noticed_at_idx`): the count its entries, the names as many of
 * them as an answer holds, whatever the number of the other instances. The reason is read from the end of the canonical text,
 * where its key sorts, since a text of the instance may hold a character that PostgreSQL's JSON functions refuse.
 */
export async function readPostgresqlStoppedInstances(session: PostgresqlSession, after: StoppedInstancesPosition | null = null): Promise<StoppedInstancesReading> {
  const { rows } = await session.query({
    text: `
      WITH named AS (
        SELECT process_instance_id, stop_noticed_at_epoch_ms,
          coalesce(current_stopped, 'endedOutsideEngine') AS stopped,
          substring(right(current_json, 120) FROM '"stopReason":"([A-Za-z]+)","stopped":"[A-Za-z]+"[}]$') AS stop_reason
        FROM bpmn_platform.operate_execution_publications
        WHERE stop_noticed_at_epoch_ms IS NOT NULL AND ${isKeptSql}
          ${after === null ? "" : "AND (stop_noticed_at_epoch_ms, process_instance_id) < ($2::bigint, $3::bytea)"}
        ORDER BY stop_noticed_at_epoch_ms DESC, process_instance_id DESC
        LIMIT $1
      )
      SELECT (
        SELECT count(*) FROM bpmn_platform.operate_execution_publications WHERE stop_noticed_at_epoch_ms IS NOT NULL AND ${isKeptSql}
      )::text AS stopped_count, named.process_instance_id, process.public_identity_json, named.stopped, named.stop_reason,
        named.stop_noticed_at_epoch_ms::text AS noticed_at
      FROM (SELECT 1) AS always
      LEFT JOIN (named JOIN bpmn_platform.operate_process_instances AS process USING (process_instance_id)) ON true
      ORDER BY named.stop_noticed_at_epoch_ms DESC, named.process_instance_id DESC
    `,
    values: [maximumNamedStoppedInstances + 1, ...(after === null ? [] : [after.noticedAtEpochMs, encodeByteText(after.processInstanceId)])],
  });
  return stoppedInstancesPage(Number(rows[0]?.stopped_count), rows.flatMap((row) => row.process_instance_id === null ? [] : [{
    processInstanceId: storedKey(row), identityJson: row.public_identity_json,
    stopped: row.stopped, stopReason: row.stop_reason, noticedAtEpochMs: row.noticed_at,
  }]));
}
