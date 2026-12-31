import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { encodePostgresqlText } from "./flow-node-occurrence-storage.js";
import { instanceSearchEveryMs, shortInstanceSearchEveryMs, type InstanceSearchChange, type InstanceSearchRepository } from "./instance-search.js";
import { definitionText, instanceSearchColumns, readDue, readInstanceSearchRow, readTold, readWaiting, replacedInstanceSearchSql, storedInstanceSearch, whole, wholeOrNull } from "./instance-search-storage.js";

const searchTable = "bpmn_platform.operate_instance_search";
const instancesTable = "bpmn_platform.operate_unrecorded_instances";
const takenUpTable = "bpmn_platform.operate_taken_up_instances";
const shortTable = "bpmn_platform.operate_short_instance_search";
const deploymentsTable = "bpmn_platform.operate_unrecorded_deployments";

/** Finds a row while a step of the search is due. A rest that ends later than the longest one counts as none, or a clock put back would stop the search. */
export const instanceSearchDueSql = `
  SELECT 1 FROM (SELECT floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint AS now_epoch_ms) AS clock
  WHERE NOT EXISTS (
    SELECT 1 FROM ${searchTable} WHERE rests_until_epoch_ms > now_epoch_ms AND rests_until_epoch_ms <= now_epoch_ms + ${instanceSearchEveryMs}
  ) OR (EXISTS (SELECT 1 FROM ${searchTable} WHERE searched_to_epoch_ms IS NOT NULL) AND NOT EXISTS (
    SELECT 1 FROM ${shortTable} WHERE rests_until_epoch_ms > now_epoch_ms AND rests_until_epoch_ms <= now_epoch_ms + ${shortInstanceSearchEveryMs}
  ))
`;

/** What is told of: each instance without those that were registered since, unless a taking up began to and did not end. Only that registers one the engine began by itself. */
const told = `
  FROM ${instancesTable} AS unrecorded
  WHERE (NOT EXISTS (
    SELECT 1 FROM bpmn_platform.operate_process_instances AS registered WHERE registered.process_instance_id = unrecorded.process_instance_id
  ) OR definition_json IS NULL OR EXISTS (SELECT 1 FROM ${takenUpTable} AS begun WHERE begun.process_instance_id = unrecorded.process_instance_id))
`;

/** The shared store's search for instances without a record, in the time of the database. */
export class PostgresqlInstanceSearchRepository implements InstanceSearchRepository {
  constructor(private readonly runtime: Pick<PostgresqlRuntime, "query" | "transaction" | "databaseClockEpochMs">) {}

  async read(): ReturnType<InstanceSearchRepository["read"]> {
    const nowEpochMs = await this.runtime.databaseClockEpochMs();
    const { rows: [row] } = await this.runtime.query({ text: `SELECT * FROM ${searchTable}` });
    const { rows: [short] } = await this.runtime.query({ text: `SELECT rests_until_epoch_ms FROM ${shortTable}` });
    return { ...readInstanceSearchRow(row), shortRestsUntilEpochMs: whole(short?.rests_until_epoch_ms ?? 0), nowEpochMs };
  }

  async endShortRound(restsUntilEpochMs: number, settled: readonly string[]): Promise<void> {
    await this.runtime.transaction(async (session) => {
      await session.query({
        text: `INSERT INTO ${shortTable} (rests_until_epoch_ms) VALUES ($1) ON CONFLICT (singleton) DO UPDATE SET rests_until_epoch_ms = excluded.rests_until_epoch_ms`,
        values: [restsUntilEpochMs],
      });
      if (settled.length > 0) await removeInstances(session, settled);
    });
  }

  async write(revision: number, { state, anew = false, found = [], answered = [], settled = [], arrived, deployed = [] }: InstanceSearchChange): Promise<boolean> {
    return await this.runtime.transaction(async (session) => {
      const { rowCount } = await session.query({
        text: `
          INSERT INTO ${searchTable} AS stored (revision, ${instanceSearchColumns})
          VALUES ($1::bigint + 1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11)
          ON CONFLICT (singleton) DO UPDATE SET ${replacedInstanceSearchSql}
          WHERE stored.revision = $1::bigint
        `,
        values: [revision, ...storedInstanceSearch(state, (value) => value)],
      });
      if (rowCount !== 1) return false;
      if (anew) for (const table of [instancesTable, deploymentsTable]) await session.query({ text: `DELETE FROM ${table}` });
      if (found.length > 0) {
        await session.query({
          text: `
            INSERT INTO ${instancesTable} (process_instance_id, definition_json, deployment_id, start_state, asks_at_epoch_ms)
            SELECT process_instance_id, definition_json, deployment_id, 'unasked', asks_at_epoch_ms
            FROM unnest($1::bytea[], $2::text[], $3::bigint[], $4::bigint[]) AS one (process_instance_id, definition_json, deployment_id, asks_at_epoch_ms)
            ON CONFLICT (process_instance_id) DO NOTHING
          `,
          values: [
            found.map(({ processInstanceId }) => encodePostgresqlText(processInstanceId)), found.map(({ definition }) => definitionText(definition)),
            found.map(({ deploymentId }) => deploymentId), found.map(({ asksAtEpochMs }) => asksAtEpochMs),
          ],
        });
      }
      if (answered.length > 0) {
        await session.query({
          text: `
            UPDATE ${instancesTable} AS stored
            SET start_state = CASE one.committed WHEN true THEN 'committed' WHEN false THEN 'undecided' ELSE stored.start_state END, asks_at_epoch_ms = one.asks_at_epoch_ms
            FROM unnest($1::bytea[], $2::boolean[], $3::bigint[]) AS one (process_instance_id, committed, asks_at_epoch_ms)
            WHERE stored.process_instance_id = one.process_instance_id
          `,
          values: [
            answered.map(({ processInstanceId }) => encodePostgresqlText(processInstanceId)), answered.map(({ committed }) => committed),
            answered.map(({ asksAtEpochMs }) => asksAtEpochMs),
          ],
        });
      }
      if (settled.length > 0) await removeInstances(session, settled);
      if (deployed.length > 0) {
        await session.query({
          text: `
            INSERT INTO ${deploymentsTable} (deployment_id, process_id, source_sha256)
            SELECT * FROM unnest($1::bigint[], $2::text[], $3::text[]) ON CONFLICT (deployment_id) DO UPDATE SET process_id = excluded.process_id, source_sha256 = excluded.source_sha256
          `,
          values: [deployed.map(({ deploymentId }) => deploymentId), deployed.map(({ processId }) => processId), deployed.map(({ sourceSha256 }) => sourceSha256)],
        });
      }
      if (arrived !== undefined && arrived.definitions.length + arrived.deploymentIds.length > 0) {
        await session.query({
          text: `UPDATE ${instancesTable} SET asks_at_epoch_ms = $2::bigint WHERE start_state = 'committed' AND asks_at_epoch_ms > $2::bigint AND (definition_json = ANY($1::text[]) OR deployment_id = ANY($3::bigint[]))`,
          values: [arrived.definitions.map((definition) => definitionText(definition)), arrived.asksAtEpochMs, arrived.deploymentIds],
        });
      }
      return true;
    });
  }

  async due(nowEpochMs: number, limit: number, passOver?: Parameters<InstanceSearchRepository["due"]>[2]): ReturnType<InstanceSearchRepository["due"]> {
    return await readDue(limit, async (from) => (await this.runtime.query({
      text: `
        SELECT process_instance_id, start_state, definition_json, deployment_id,
          EXISTS (SELECT 1 FROM ${takenUpTable} AS begun WHERE begun.process_instance_id = due.process_instance_id)
            OR (definition_json IS NULL AND EXISTS (SELECT 1 FROM bpmn_platform.operate_process_instances AS held WHERE held.process_instance_id = due.process_instance_id)) AS begun
        FROM ${instancesTable} AS due WHERE asks_at_epoch_ms <= $1 ORDER BY asks_at_epoch_ms, process_instance_id LIMIT $2 OFFSET $3
      `,
      values: [nowEpochMs, limit, from],
    })).rows, passOver);
  }

  async waiting(nowEpochMs: number): ReturnType<InstanceSearchRepository["waiting"]> {
    const { rows } = await this.runtime.query({
      text: `SELECT DISTINCT definition_json, deployment_id FROM ${instancesTable} WHERE start_state = 'committed' AND asks_at_epoch_ms > $1`,
      values: [nowEpochMs],
    });
    return readWaiting(rows);
  }

  async hasUnrecorded(): ReturnType<InstanceSearchRepository["hasUnrecorded"]> {
    const { rowCount } = await this.runtime.query({ text: `SELECT 1 ${told} AND start_state <> 'undecided' LIMIT 1` });
    return rowCount === 1;
  }

  async tell(unaskedSinceEpochMs: number, versions: number, passOver?: Parameters<InstanceSearchRepository["tell"]>[2]): ReturnType<InstanceSearchRepository["tell"]> {
    const { rows: [counts] } = await this.runtime.query({
      text: `
        SELECT min(asks_at_epoch_ms) FILTER (WHERE start_state = 'unasked') AS first_unasked_at_epoch_ms,
          count(*) FILTER (WHERE start_state = 'unasked' AND asks_at_epoch_ms <= $1::bigint) AS unasked,
          count(*) FILTER (WHERE start_state = 'undecided') AS undecided,
          (SELECT count(*) FROM ${takenUpTable} AS begun
            WHERE NOT EXISTS (SELECT 1 FROM ${instancesTable} AS open WHERE open.process_instance_id = begun.process_instance_id)) AS taken_up ${told}
      `,
      values: [unaskedSinceEpochMs],
    });
    const { rows } = await this.runtime.query({
      text: `
        SELECT definition_json, count(*) AS instances ${told} AND start_state = 'committed' AND definition_json IS NOT NULL
        GROUP BY definition_json
        -- What cannot be read has no place in this order and comes last. A cast of it would fail the whole notice.
        ORDER BY CASE WHEN pg_input_is_valid(definition_json, 'jsonb') THEN definition_json::json #>> '{ref,definitionKey}' END COLLATE "C",
          CASE WHEN pg_input_is_valid(definition_json, 'jsonb') THEN
            CASE WHEN pg_input_is_valid(definition_json::json #>> '{ref,version}', 'bigint') THEN (definition_json::json #>> '{ref,version}')::bigint END END,
          definition_json COLLATE "C"
        LIMIT $1
      `,
      values: [versions],
    });
    const { rows: deployments } = await this.runtime.query({
      text: `
        SELECT deployment_id, process_id, source_sha256, instances FROM (
          SELECT deployment_id, count(*) AS instances ${told} AND start_state = 'committed' AND definition_json IS NULL GROUP BY deployment_id
        ) AS counted LEFT JOIN ${deploymentsTable} USING (deployment_id) ORDER BY deployment_id LIMIT $1
      `,
      values: [versions],
    });
    return { firstUnaskedAtEpochMs: wholeOrNull(counts?.first_unasked_at_epoch_ms), unasked: whole(counts?.unasked), undecided: whole(counts?.undecided), takenUp: whole(counts?.taken_up), ...readTold(rows, deployments, passOver) };
  }
}

async function removeInstances(session: Pick<PostgresqlSession, "query">, processInstanceIds: readonly string[]): Promise<void> {
  await session.query({ text: `DELETE FROM ${instancesTable} WHERE process_instance_id = ANY($1::bytea[])`, values: [processInstanceIds.map(encodePostgresqlText)] });
}
