import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";

import { severalMarks } from "./instance-look.js";
import type { InstanceLookRepository, WholeLook } from "./instance-look.js";
import { actionHeadsSql, isActedOnSinceSql } from "./later-actions.js";
import type { ActionHeads } from "./later-actions.js";
import type { RecoveryCause } from "./recovery-contracts.js";

const lookTable = "bpmn_platform.instance_look";
const readingsTable = "bpmn_platform.instance_readings";
const silenceTable = "bpmn_platform.engine_silence";
const openInstances = "bpmn_platform.open_instances";

/** What stands for a mark in `listed_mark` where there is none, as `severalMarks` does. Every mark of an instance has a colon in it. */
const Listed = { WithoutMark: "none", Missing: "missing" } as const;

/** The mark of an instance that runs no more: the list shows its last step by lacking it. */
export const endedMark = Listed.Missing;

/** The first pause before an instance is read again whose new mark the list does not show yet; it doubles up to the longest. */
const firstPauseMs = 5_000;
const longestPauseMs = 300_000;
const pausesUntilLongest = 7;

/** An instance that nothing is told of is read again after this long all the same, one after the other. */
const uncheckedForAtMostMs = 3_600_000;
/** Some instance is asked at least this often, or nobody would notice that no Worker of the engine runs while nothing happens. */
const engineUnaskedForAtMostMs = 60_000;
/** A look that began this long ago is late, as Temporal refuses its pages or something else keeps it, and so is a list that lacks a step for so long. */
const lookLateAfterMs = 30_000;
/** A silence that was this long was an outage and not one instance that never answers, whose question another one refutes sooner. */
const outageFromMs = 30_000;

const nowSql = "(SELECT floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint)";

/** A stored time after this one is from before the clock was put back. Less than a second a clock may be corrected at any time. */
const latestTimeSql = (now: string): string => `${now} + 1000`;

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
 * Stores what a whole look at the engine's list tells of the stored readings, in the caller's transaction: four statements, however
 * many instances there are, and one row for each instance of which the list shows something new. The last one deletes the readings of the
 * instances that ended and that the list shows no more, with all that was stored of them. They stay until then, so that whoever holds a
 * copy of the readings can ask which of them have ended.
 *
 * Temporal writes the list behind the instances and promises no limit, so an unchanged list alone proves nothing. It is late for as long
 * as it shows an instance as it did before a reading that told another mark: then no instance counts as unchanged since that reading.
 * That ends when the list shows a later step of any other instance, since one that it has lost for good must not age all the others.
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
      ), known AS (
        SELECT stored.*, COALESCE(listed.mark, '${Listed.Missing}') AS mark, COALESCE(listed.listed_at_epoch_ms, CAST($4 AS bigint)) AS listed_at_epoch_ms
        FROM ${readingsTable} AS stored LEFT JOIN listed ON listed.process_instance_id = stored.process_instance_id
        WHERE stored.read_at_epoch_ms <= CAST($5 AS bigint)
      ), shown (through_epoch_ms) AS (
        SELECT max(times.epoch_ms) FROM (
          SELECT CASE
            WHEN mark = read_mark THEN changed_after_epoch_ms
            WHEN listed_mark = read_mark AND strpos(mark, ':') > 0 THEN read_at_epoch_ms
          END AS epoch_ms FROM known
          UNION ALL SELECT shown_through_epoch_ms FROM ${lookTable} WHERE shown_through_epoch_ms <= CAST($4 AS bigint)
        ) AS times
      )
      UPDATE ${lookTable}
      SET shown_through_epoch_ms = (SELECT through_epoch_ms FROM shown),
          unshown_since_epoch_ms = (
            SELECT min(known.unshown_since_epoch_ms) FROM known
            WHERE known.mark <> known.read_mark AND known.mark = COALESCE(known.answered_mark, '${Listed.Missing}')
              AND known.mark NOT IN ('${Listed.WithoutMark}', '${severalMarks}') AND known.unshown_since_epoch_ms < known.listed_at_epoch_ms
              AND (known.unshown_since_epoch_ms <= (SELECT through_epoch_ms FROM shown)) IS NOT TRUE
          ),
          put_back_at_epoch_ms = COALESCE(
            (SELECT max(older_since_epoch_ms) FROM bpmn_platform.operate_engine_population),
            CASE WHEN put_back_at_epoch_ms <= CAST($4 AS bigint) THEN put_back_at_epoch_ms END
          )
    `,
    values: [...listedColumns(look), look.beganAtEpochMs, look.endedAtEpochMs],
  });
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
            WHEN stored.read_at_epoch_ms < CAST($6 AS bigint) AND CAST($6 AS bigint) < CAST($4 AS bigint) THEN CAST($6 AS bigint)
            ELSE stored.read_at_epoch_ms
          END,
          unshown_since_epoch_ms = CASE
            WHEN stored.listed_mark IS NULL AND told.mark = '${Listed.Missing}' AND told.mark IS DISTINCT FROM stored.read_mark THEN stored.unshown_since_epoch_ms
          END
      FROM told
      WHERE stored.process_instance_id = told.process_instance_id
        AND stored.listed_mark IS DISTINCT FROM told.mark
        AND (told.mark = stored.read_mark OR stored.read_at_epoch_ms NOT BETWEEN told.listed_at_epoch_ms AND CAST($5 AS bigint))
    `,
    values: [...listedColumns(look), look.beganAtEpochMs, look.endedAtEpochMs, after],
  });
  const { rowCount: deleted } = await session.query({
    text: `
      DELETE FROM ${readingsTable} AS stored
      WHERE NOT EXISTS (SELECT 1 FROM ${openInstances} AS open WHERE open.process_instance_id = stored.process_instance_id)
        AND stored.process_instance_id NOT IN (SELECT * FROM unnest($1::bytea[]))
    `,
    values: [look.listed.map(({ processInstanceId }) => Buffer.from(processInstanceId, "utf8"))],
  });
  if (deleted !== null && deleted > 0) {
    await session.query({ text: `UPDATE ${lookTable} SET deleted_readings = deleted_readings + CAST($1 AS bigint)`, values: [deleted] });
  }
  return true;
}

function listedColumns({ listed }: WholeLook): readonly unknown[] {
  return [
    listed.map(({ processInstanceId }) => Buffer.from(processInstanceId, "utf8")), listed.map(({ mark }) => mark ?? Listed.WithoutMark),
    listed.map(({ listedAtEpochMs }) => listedAtEpochMs),
  ];
}

/** What is known before the engine is asked about an instance, all of it from one statement. */
export type InstanceBeforeReading = Readonly<{
  /** When the reading begins, by the clock of the database. */
  nowEpochMs: number;
  /** What the engine's list showed of the instance last. */
  listedMark: string | null;
  actionHeads: ActionHeads;
}>;

export async function foundInstance(
  session: Pick<PostgresqlSession, "query">, processInstanceId: string, now: string = nowSql,
): Promise<InstanceBeforeReading> {
  const { rows: [row] } = await session.query({
    text: `
      SELECT ${now} AS now_epoch_ms, (SELECT listed_mark FROM ${readingsTable} WHERE process_instance_id = $1) AS listed_mark, ${actionHeadsSql}
    `,
    values: [Buffer.from(processInstanceId, "utf8")],
  });
  const listed = row?.listed_mark ?? null;
  if (listed !== null && typeof listed !== "string") throw new TypeError("the listed mark of an instance is damaged");
  return { nowEpochMs: time(row?.now_epoch_ms), listedMark: listed, actionHeads: { work: time(row?.work_action_head), operate: time(row?.operate_action_head) } };
}

export type InstanceReadingRecord = Readonly<{
  processInstanceId: string;
  /** When the reading began, by the clock of the database. */
  readAtEpochMs: number;
  /** The mark that the engine told, `endedMark` of an instance that runs no more. */
  mark: string | null;
  /** What `foundInstance` told before the engine was asked. */
  listedMark: string | null;
  /** When the instance has to be read again without a step of it. */
  lookAgainAtEpochMs: number | null;
  /** Whether a part of the answer could not be used. The instance then stays due, and the pauses of its lease grow. */
  incomplete: boolean;
  actionHeads: ActionHeads;
}>;

/** How many readings in a row the list did not catch up with, this one included. */
const readingsInVain = `CASE WHEN stored.listed_mark = excluded.read_mark THEN 0
  WHEN stored.answered_mark IS NOT DISTINCT FROM excluded.answered_mark THEN stored.readings_in_vain + 1 ELSE 1 END`;

/**
 * Stores that an instance was read, in the transaction that stores what was read of it and that ends the lease under which it was asked.
 * So the readings come in the order of the leases, and a clock that was put back keeps no newer one away.
 *
 * The engine's list is written behind the engine, mostly within milliseconds. After 4,500 starts in 68 seconds it was complete only 91
 * seconds later (on SQLite visibility, 2026-12-31; whether the engine or the list took them was not measured). Until then it shows a mark
 * that is not the one that was read. So an
 * instance that was read for what the list shows is not read for it a second time at once, but after pauses that grow; anything else in
 * the list has it read at the next poll.
 */
export async function recordReading(session: Pick<PostgresqlSession, "query">, reading: InstanceReadingRecord): Promise<void> {
  await session.query({
    text: `
      INSERT INTO ${readingsTable} AS stored (
        process_instance_id, read_at_epoch_ms, read_mark, answered_mark, behind_since_epoch_ms, readings_in_vain, read_again_at_epoch_ms,
        look_again_at_epoch_ms, work_action_head, operate_action_head, incomplete, unshown_since_epoch_ms, schema_epoch
      ) VALUES (
        $1, CAST($2 AS bigint), $3, $4, CAST($2 AS bigint), 1, CAST($2 AS bigint) + ${String(firstPauseMs)},
        $5, $6, $7, $8, CASE WHEN CAST($3 AS text) IS NOT NULL THEN CAST($2 AS bigint) END, ${String(platformSchemaEpoch)}
      )
      ON CONFLICT (process_instance_id) DO UPDATE
      SET changed_after_epoch_ms = CASE
            WHEN stored.read_at_epoch_ms > excluded.read_at_epoch_ms THEN NULL
            WHEN stored.read_mark = excluded.read_mark THEN stored.changed_after_epoch_ms
            ELSE stored.read_at_epoch_ms
          END,
          unshown_since_epoch_ms = CASE
            WHEN stored.listed_mark = excluded.read_mark THEN NULL
            WHEN stored.unshown_since_epoch_ms < excluded.unshown_since_epoch_ms THEN stored.unshown_since_epoch_ms
            ELSE excluded.unshown_since_epoch_ms
          END,
          read_at_epoch_ms = excluded.read_at_epoch_ms, unanswered_since_epoch_ms = NULL, unsettled_attempts = 0, incomplete = excluded.incomplete,
          read_mark = excluded.read_mark, answered_mark = excluded.answered_mark,
          behind_since_epoch_ms = CASE WHEN stored.listed_mark = excluded.read_mark THEN NULL ELSE excluded.read_at_epoch_ms END,
          readings_in_vain = ${readingsInVain},
          read_again_at_epoch_ms = CASE
            WHEN stored.listed_mark = excluded.read_mark THEN NULL
            WHEN ${readingsInVain} >= ${String(pausesUntilLongest)} THEN excluded.read_at_epoch_ms + ${String(longestPauseMs)}
            ELSE excluded.read_at_epoch_ms + (${String(firstPauseMs)} << (${readingsInVain} - 1))
          END,
          look_again_at_epoch_ms = excluded.look_again_at_epoch_ms, work_action_head = excluded.work_action_head,
          operate_action_head = excluded.operate_action_head, schema_epoch = excluded.schema_epoch
    `,
    values: [
      Buffer.from(reading.processInstanceId, "utf8"), reading.readAtEpochMs, reading.mark, reading.listedMark, reading.lookAgainAtEpochMs,
      reading.actionHeads.work, reading.actionHeads.operate, reading.incomplete,
    ],
  });
}

/**
 * Stores that a question about an instance got no answer. What was read of it before stays, with its age; one that was never read is
 * told as one without an answer. `asked` is what `foundInstance` told before the question.
 *
 * Where the answer took a Worker of the engine, the engine itself counts as silent since the question, unless another instance was read
 * meanwhile. The first answer ends the silence (`endSilence`).
 */
export async function recordUnanswered(
  session: Pick<PostgresqlSession, "query">, processInstanceId: string, { nowEpochMs, actionHeads }: InstanceBeforeReading,
): Promise<void> {
  await session.query({
    text: `
      INSERT INTO ${readingsTable} AS stored (process_instance_id, unanswered_since_epoch_ms, work_action_head, operate_action_head, schema_epoch)
      VALUES ($1, CAST($2 AS bigint), $3, $4, ${String(platformSchemaEpoch)})
      ON CONFLICT (process_instance_id) DO UPDATE
      SET unsettled_attempts = 0,
          unanswered_since_epoch_ms = CASE WHEN stored.read_at_epoch_ms IS NULL THEN COALESCE(stored.unanswered_since_epoch_ms, excluded.unanswered_since_epoch_ms) END
      WHERE stored.unsettled_attempts > 0
    `,
    values: [Buffer.from(processInstanceId, "utf8"), nowEpochMs, actionHeads.work, actionHeads.operate],
  });
  await session.query({
    text: `
      INSERT INTO ${silenceTable} (since_epoch_ms)
      SELECT CAST($1 AS bigint) WHERE NOT EXISTS (
        SELECT 1 FROM ${readingsTable} WHERE read_at_epoch_ms >= CAST($1 AS bigint) AND read_at_epoch_ms <= ${latestTimeSql(nowSql)}
      )
      ON CONFLICT (singleton) DO NOTHING
    `,
    values: [nowEpochMs],
  });
}

/**
 * Notes that a Worker of the engine answered. The items of `family` that an outage made wait for longer and longer are due at once then, or
 * a list with few instances would stay as old as the outage for minutes after it.
 */
export async function endSilence(session: Pick<PostgresqlSession, "query">, family: string): Promise<void> {
  const { rows: [silence] } = await session.query({ text: `DELETE FROM ${silenceTable} RETURNING since_epoch_ms <= ${nowSql} - ${String(outageFromMs)} AS outage` });
  if (silence?.outage !== true) return;
  await session.query({
    text: "UPDATE bpmn_platform.recovery_leases SET next_attempt_at = statement_timestamp() WHERE family = $1 AND state = 'ready' AND next_attempt_at > statement_timestamp()",
    values: [family],
  });
}

/**
 * The open instances to be read now, as `candidate_key`: one that was never read, or not whole, one of which the list shows another mark
 * than was read and answered, or the same for longer than its pause, one whose time to look again has come, one that an action was
 * committed for since, one that was read before Temporal was put back or before the clock was, and one that another release read.
 */
export function dueReadingsSql(now: string = nowSql): string {
  return `
    SELECT open.process_instance_id AS candidate_key
    FROM ${openInstances} AS open
    LEFT JOIN ${readingsTable} AS reading ON reading.process_instance_id = open.process_instance_id
    WHERE reading.read_at_epoch_ms IS NULL OR reading.incomplete
      OR ((reading.listed_mark = reading.read_mark) IS NOT TRUE AND (
        reading.listed_mark IS DISTINCT FROM reading.answered_mark
        OR reading.read_again_at_epoch_ms <= ${now} OR reading.read_again_at_epoch_ms > ${now} + ${String(longestPauseMs)}
      ))
      OR open.process_instance_id IN (SELECT process_instance_id FROM bpmn_platform.open_instances_without_part)
      OR reading.look_again_at_epoch_ms <= ${now}
      OR reading.schema_epoch <> ${String(platformSchemaEpoch)}
      OR reading.read_at_epoch_ms > ${latestTimeSql(now)}
      OR reading.read_at_epoch_ms < (SELECT older_since_epoch_ms FROM bpmn_platform.operate_engine_population)
      OR reading.read_at_epoch_ms < (SELECT put_back_at_epoch_ms FROM ${lookTable})
      OR ${isActedOnSinceSql("reading")}
  `;
}

/**
 * The safety net, as `candidate_key`: the open instance that was read longest ago, although nothing is told of it, where its turn has come.
 * That is once an hour for each, but a recovery Worker asks for no more than 1,800 an hour (`InstanceReading`), so with 5,000 open instances
 * and one Worker a turn takes about 2.8 hours. It is also at once while nothing else shows how things are: while the engine is silent, while
 * the look at its list or the list itself is late, and where nobody was read for a minute. An instance whose question waits for its next
 * attempt is passed over, so that a silent engine is asked about another one. The limit is `$1`.
 */
export function longestUnreadSql(family: string, now: string = nowSql): string {
  return `
    SELECT reading.process_instance_id AS candidate_key
    FROM ${readingsTable} AS reading
    WHERE EXISTS (SELECT 1 FROM ${openInstances} AS open WHERE open.process_instance_id = reading.process_instance_id)
      AND NOT EXISTS (SELECT 1 FROM bpmn_platform.recovery_leases AS lease WHERE lease.family = '${family}' AND lease.item_key = reading.process_instance_id)
      AND (
        reading.read_at_epoch_ms <= ${now} - ${String(uncheckedForAtMostMs)}
        OR EXISTS (SELECT 1 FROM ${silenceTable})
        OR NOT EXISTS (
          SELECT 1 FROM ${lookTable}
          WHERE began_at_epoch_ms > ${now} - ${String(lookLateAfterMs)} AND COALESCE(unshown_since_epoch_ms, began_at_epoch_ms) > ${now} - ${String(lookLateAfterMs)}
        )
        OR NOT EXISTS (SELECT 1 FROM ${readingsTable} AS recent WHERE recent.read_at_epoch_ms > ${now} - ${String(engineUnaskedForAtMostMs)})
      )
    ORDER BY reading.read_at_epoch_ms LIMIT $1
  `;
}

/**
 * What a list has to know of all readings together, as one row: `has_begun` is whether any Worker ever read anything, and
 * `last_answer_at_epoch_ms` when the engine is known to have told something last, which is the last look while it answers. Where every
 * time is one to come, nobody knows it, but then each open instance counts as one that was not read (`fresh_readings`).
 */
export const readingsContextSql = `
  SELECT
    clock.now_epoch_ms,
    look.began_at_epoch_ms IS NOT NULL OR EXISTS (SELECT 1 FROM ${readingsTable} WHERE read_at_epoch_ms IS NOT NULL) AS has_begun,
    COALESCE(silence.since_epoch_ms, GREATEST(CASE WHEN look.began_at_epoch_ms <= ${latestTimeSql("clock.now_epoch_ms")} THEN look.began_at_epoch_ms END, last.read_at_epoch_ms), clock.now_epoch_ms) AS last_answer_at_epoch_ms,
    COALESCE(look.deleted_readings, 0) AS deleted_readings,
    ${actionHeadsSql}
  FROM (SELECT ${nowSql} AS now_epoch_ms) AS clock
  CROSS JOIN (SELECT max(read_at_epoch_ms) AS read_at_epoch_ms FROM ${readingsTable} WHERE read_at_epoch_ms <= ${latestTimeSql(nowSql)}) AS last
  LEFT JOIN ${lookTable} AS look ON look.singleton
  LEFT JOIN ${silenceTable} AS silence ON silence.singleton
`;

/** How many instances have an Activity that is under way or waits for its Worker. */
export const withActivitiesSql = `SELECT count(*) AS instances FROM ${readingsTable} WHERE look_again_at_epoch_ms IS NOT NULL`;

/**
 * Up to when a stored reading is known to hold where the steps that wait for a Worker belong to it, over the reading `reading` and its row
 * `fresh` of `fresh_readings`: an Activity changes without a step, so while there is one the list tells nothing of it.
 */
export function freshWithActivitiesSql(reading: string, fresh: string): string {
  return `CASE WHEN ${reading}.look_again_at_epoch_ms IS NOT NULL AND ${reading}.read_at_epoch_ms < ${fresh}.fresh_at_epoch_ms
    THEN ${reading}.read_at_epoch_ms ELSE ${fresh}.fresh_at_epoch_ms END`;
}

/** What one module makes of the answer about an instance, prepared before the reading's transaction begins. */
export type InstancePart = Readonly<{
  /** What there is to report of it. */
  cause: RecoveryCause;
  /** Whether the answer could be used. */
  isWhole: boolean;
  /** Locks the module's registration and says whether the answer may still be stored; one from before a commit may not. */
  lock(session: PostgresqlSession, actionHeads: ActionHeads): Promise<boolean>;
  store(session: PostgresqlSession, readAtEpochMs: number): Promise<void>;
}>;

/**
 * Stores a reading with all its parts in the caller's transaction, or nothing of it where one of them is out of date: it then stays due.
 * The registrations are locked first and in the order of `parts`, as whoever commits an action locks them.
 */
export async function storeReading(session: PostgresqlSession, reading: Omit<InstanceReadingRecord, "incomplete">, parts: readonly InstancePart[], isWhole: boolean): Promise<void> {
  for (const part of parts) if (!await part.lock(session, reading.actionHeads)) return;
  await recordReading(session, { ...reading, incomplete: !isWhole });
  for (const part of parts) await part.store(session, reading.readAtEpochMs);
}

/** So many attempts in a row that settled nothing show that the instance is at fault. One alone may have met a Worker that was stopped. */
export const unsettledAttemptsAtFault = 2;

/**
 * Notes that an attempt at an instance settled nothing, as its Worker ended or the database refused what it wrote, and returns how many
 * did so in a row. From `unsettledAttemptsAtFault` on it stores `parts` as well, which tell the instance as unreadable, so that somebody
 * learns of one that never can be read; `atLeast` counts for more where one attempt is proof enough. The instance stays due.
 */
export async function storeUnsettled(
  session: PostgresqlSession, processInstanceId: string, { nowEpochMs, actionHeads }: InstanceBeforeReading, parts: readonly InstancePart[], atLeast = 1,
): Promise<number> {
  for (const part of parts) if (!await part.lock(session, actionHeads)) return 0;
  const { rows: [row] } = await session.query({
    text: `
      INSERT INTO ${readingsTable} AS stored (process_instance_id, unsettled_attempts, work_action_head, operate_action_head, schema_epoch)
      VALUES ($1, CAST($2 AS integer), $3, $4, ${String(platformSchemaEpoch)})
      ON CONFLICT (process_instance_id) DO UPDATE
      SET unsettled_attempts = CASE WHEN stored.unsettled_attempts + 1 < excluded.unsettled_attempts THEN excluded.unsettled_attempts ELSE stored.unsettled_attempts + 1 END,
          incomplete = true
      RETURNING unsettled_attempts
    `,
    values: [Buffer.from(processInstanceId, "utf8"), atLeast, actionHeads.work, actionHeads.operate],
  });
  const attempts = time(row?.unsettled_attempts);
  if (attempts >= unsettledAttemptsAtFault) for (const part of parts) await part.store(session, nowEpochMs);
  return attempts;
}

function timeOrNull(value: unknown): number | null {
  return value === null || value === undefined ? null : time(value);
}

function time(value: unknown): number {
  const epochMs = typeof value === "string" && /^[0-9]+$/u.test(value) ? Number(value) : value;
  if (typeof epochMs !== "number" || !Number.isSafeInteger(epochMs) || epochMs < 0) throw new TypeError("a stored time of the instances is damaged");
  return epochMs;
}
