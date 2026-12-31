import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";

import type { InstanceLookRepository, WholeLook } from "./instance-look.js";

const lookTable = "bpmn_platform.instance_look";
const readingsTable = "bpmn_platform.instance_readings";

/** What stands for a mark in `listed_mark` where there is none. Every mark of an instance has a colon in it. */
const Listed = { WithoutMark: "none", Missing: "missing" } as const;

/** The first pause before an instance is read again whose new mark the list does not show yet; it doubles up to the longest. */
const firstPauseMs = 5_000;
const longestPauseMs = 300_000;
const pausesUntilLongest = 7;

const nowSql = "(SELECT floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint)";

/** Finds a row while a look at the list is due. One that began at a time to come counts as none, or a clock put back would stop the looks. */
export const instanceLookDueSql = `
  SELECT 1 WHERE NOT EXISTS (
    SELECT 1 FROM ${lookTable} WHERE began_at_epoch_ms <= ${nowSql} AND rests_until_epoch_ms > ${nowSql}
  )
`;

export class PostgresqlInstanceLookRepository implements InstanceLookRepository {
  constructor(private readonly runtime: Pick<PostgresqlRuntime, "query" | "transaction">) {}

  async read(): ReturnType<InstanceLookRepository["read"]> {
    const { rows: [row] } = await this.runtime.query({
      text: `SELECT ${nowSql} AS now_epoch_ms, (SELECT began_at_epoch_ms FROM ${lookTable}) AS began_at_epoch_ms`,
    });
    return { beganAtEpochMs: timeOrNull(row?.began_at_epoch_ms), nowEpochMs: time(row?.now_epoch_ms) };
  }

  async write(after: number | null, look: WholeLook): Promise<boolean> {
    return await this.runtime.transaction(async (session) => await recordLook(session, after, look));
  }
}

/**
 * Stores what a whole look at the engine's list tells of the stored readings, in the caller's transaction: two statements, however
 * many instances there are, and one row for each instance of which the list shows something new.
 *
 * What was read shows only what the engine had at the look before, so from then on it is behind. A page that was asked for before
 * the instance was read may show less than the reading, so only the mark that was read is news in it, and the next look tells the rest.
 */
export async function recordLook(session: Pick<PostgresqlSession, "query">, after: number | null, look: WholeLook): Promise<boolean> {
  const { rowCount } = await session.query({
    text: `
      INSERT INTO ${lookTable} AS stored (began_at_epoch_ms, rests_until_epoch_ms)
      VALUES (CAST($1 AS bigint), CAST($2 AS bigint))
      ON CONFLICT (singleton) DO UPDATE SET began_at_epoch_ms = excluded.began_at_epoch_ms, rests_until_epoch_ms = excluded.rests_until_epoch_ms
      WHERE stored.began_at_epoch_ms = CAST($3 AS bigint)
    `,
    values: [look.beganAtEpochMs, look.restsUntilEpochMs, after],
  });
  if (rowCount !== 1) return false;
  await session.query({
    text: `
      WITH listed (process_instance_id, mark, listed_at_epoch_ms) AS (
        SELECT * FROM unnest($1::bytea[], $2::text[], $3::bigint[])
      ), told AS (
        SELECT known.process_instance_id, COALESCE(listed.mark, '${Listed.Missing}') AS mark,
          COALESCE(listed.listed_at_epoch_ms, CAST($4 AS bigint)) AS listed_at_epoch_ms
        FROM ${readingsTable} AS known LEFT JOIN listed ON listed.process_instance_id = known.process_instance_id
      )
      UPDATE ${readingsTable} AS stored
      SET listed_mark = told.mark,
          behind_since_epoch_ms = CASE
            WHEN told.mark = stored.read_mark THEN NULL
            WHEN stored.behind_since_epoch_ms IS NOT NULL THEN stored.behind_since_epoch_ms
            WHEN stored.read_at_epoch_ms < CAST($6 AS bigint) THEN CAST($6 AS bigint)
            ELSE stored.read_at_epoch_ms
          END
      FROM told
      WHERE stored.process_instance_id = told.process_instance_id
        AND stored.listed_mark IS DISTINCT FROM told.mark
        AND (told.mark = stored.read_mark OR stored.read_at_epoch_ms NOT BETWEEN told.listed_at_epoch_ms AND CAST($5 AS bigint))
    `,
    values: [
      look.listed.map(({ processInstanceId }) => Buffer.from(processInstanceId, "utf8")), look.listed.map(({ mark }) => mark ?? Listed.WithoutMark),
      look.listed.map(({ listedAtEpochMs }) => listedAtEpochMs), look.beganAtEpochMs, look.endedAtEpochMs, after,
    ],
  });
  return true;
}

/** What is known of an instance before the engine is asked: what the list shows of it, and since when the stored reading is behind. */
export async function foundInstance(session: Pick<PostgresqlSession, "query">, processInstanceId: string,
): Promise<Readonly<{ listedMark: string | null; behindSinceEpochMs: number | null }>> {
  const { rows: [row] } = await session.query({
    text: `SELECT listed_mark, behind_since_epoch_ms FROM ${readingsTable} WHERE process_instance_id = $1`,
    values: [Buffer.from(processInstanceId, "utf8")],
  });
  const listed = row?.listed_mark ?? null;
  if (listed !== null && typeof listed !== "string") throw new TypeError("the listed mark of an instance is damaged");
  return { listedMark: listed, behindSinceEpochMs: timeOrNull(row?.behind_since_epoch_ms) };
}

export type InstanceReadingRecord = Readonly<{
  processInstanceId: string;
  /** When the reading began, by the clock of the database. */
  readAtEpochMs: number;
  mark: string | null;
  /** What `foundInstance` told before the engine was asked. */
  listedMark: string | null;
  /** When the instance has to be read again without a step of it. */
  lookAgainAtEpochMs: number | null;
  actionHeads: Readonly<{ work: number; operate: number }>;
}>;

/** How many readings in a row the list did not catch up with, this one included. */
const readingsInVain = `CASE WHEN stored.listed_mark = excluded.read_mark THEN 0
  WHEN stored.answered_mark IS NOT DISTINCT FROM excluded.answered_mark THEN stored.readings_in_vain + 1 ELSE 1 END`;

/**
 * Stores that an instance was read, in the transaction that stores what was read of it. One read later stays.
 *
 * The engine's list is written behind the engine, mostly within milliseconds, but after 4,500 starts in 68 seconds it was complete only
 * 91 seconds later (measured on SQLite visibility, 2026-12-31). Until then it shows a mark that is not the one that was read. So an
 * instance that was read for what the list shows is not read for it a second time at once, but after pauses that grow; anything else in
 * the list has it read at the next poll.
 */
export async function recordReading(session: Pick<PostgresqlSession, "query">, reading: InstanceReadingRecord): Promise<void> {
  await session.query({
    text: `
      INSERT INTO ${readingsTable} AS stored (
        process_instance_id, read_at_epoch_ms, read_mark, answered_mark, behind_since_epoch_ms, readings_in_vain, read_again_at_epoch_ms,
        look_again_at_epoch_ms, work_action_head, operate_action_head, schema_epoch
      ) VALUES (
        $1, CAST($2 AS bigint), $3, $4, CAST($2 AS bigint), 1, CAST($2 AS bigint) + ${String(firstPauseMs)},
        $5, $6, $7, ${String(platformSchemaEpoch)}
      )
      ON CONFLICT (process_instance_id) DO UPDATE
      SET read_at_epoch_ms = excluded.read_at_epoch_ms, read_mark = excluded.read_mark, answered_mark = excluded.answered_mark,
          behind_since_epoch_ms = CASE WHEN stored.listed_mark = excluded.read_mark THEN NULL ELSE excluded.read_at_epoch_ms END,
          readings_in_vain = ${readingsInVain},
          read_again_at_epoch_ms = CASE
            WHEN stored.listed_mark = excluded.read_mark THEN NULL
            WHEN ${readingsInVain} >= ${String(pausesUntilLongest)} THEN excluded.read_at_epoch_ms + ${String(longestPauseMs)}
            ELSE excluded.read_at_epoch_ms + (${String(firstPauseMs)} << (${readingsInVain} - 1))
          END,
          look_again_at_epoch_ms = excluded.look_again_at_epoch_ms, work_action_head = excluded.work_action_head,
          operate_action_head = excluded.operate_action_head, schema_epoch = excluded.schema_epoch
      WHERE stored.read_at_epoch_ms <= excluded.read_at_epoch_ms
    `,
    values: [
      Buffer.from(reading.processInstanceId, "utf8"), reading.readAtEpochMs, reading.mark, reading.listedMark, reading.lookAgainAtEpochMs,
      reading.actionHeads.work, reading.actionHeads.operate,
    ],
  });
}

/**
 * The open instances to be read now, as `candidate_key`: one that was never read, one of which the list shows another mark than was read
 * and answered, or the same for longer than its pause, one whose time to look again has come, one that an action was committed for since,
 * one that was read before Temporal was put back, and one that another release read.
 */
export function dueReadingsSql(now: string = nowSql): string {
  return `
    SELECT open.process_instance_id AS candidate_key
    FROM bpmn_platform.open_instances AS open
    LEFT JOIN ${readingsTable} AS reading ON reading.process_instance_id = open.process_instance_id
    WHERE reading.process_instance_id IS NULL
      OR ((reading.listed_mark = reading.read_mark) IS NOT TRUE AND (
        reading.listed_mark IS DISTINCT FROM reading.answered_mark
        OR reading.read_again_at_epoch_ms <= ${now} OR reading.read_again_at_epoch_ms > ${now} + ${String(longestPauseMs)}
      ))
      OR reading.look_again_at_epoch_ms <= ${now}
      OR reading.schema_epoch <> ${String(platformSchemaEpoch)}
      OR reading.read_at_epoch_ms < (SELECT older_since_epoch_ms FROM bpmn_platform.operate_engine_population)
      OR reading.process_instance_id IN (${actedOnSince("work", "work_action_head")} UNION ALL ${actedOnSince("operate", "operate_action_head")})
  `;
}

/** The oldest number bounds what is read of the events, as in `laterActionsSql`. */
function actedOnSince(source: string, head: "work_action_head" | "operate_action_head"): string {
  return `
    SELECT acted.process_instance_id
    FROM bpmn_platform.committed_instance_actions AS later
    JOIN ${readingsTable} AS acted ON acted.process_instance_id = later.hosting_process_instance_id AND acted.${head} < later.ordinal
    WHERE later.source = '${source}' AND later.ordinal > (SELECT min(oldest.${head}) FROM ${readingsTable} AS oldest)
  `;
}

function timeOrNull(value: unknown): number | null {
  return value === null || value === undefined ? null : time(value);
}

function time(value: unknown): number {
  const epochMs = typeof value === "string" && /^[0-9]+$/u.test(value) ? Number(value) : value;
  if (typeof epochMs !== "number" || !Number.isSafeInteger(epochMs) || epochMs < 0) throw new TypeError("a stored time of the instances is damaged");
  return epochMs;
}
