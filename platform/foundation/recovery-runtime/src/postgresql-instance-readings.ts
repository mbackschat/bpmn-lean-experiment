import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";

import { severalMarks } from "./instance-look.js";
import type { InstanceLookRepository, ListedInstance, ListedPage, LookBeingStored, WholeLook } from "./instance-look.js";
import { actionHeadsSql, anyKeySql, dropOwedReadingsOfEnded, owedReadingsSql, settleOwedReading } from "./later-actions.js";
import type { ActionHeads } from "./later-actions.js";
import { leaseDueAtSql } from "./lease-due.js";
import { longestBackoffMs } from "./recovery-backoff.js";
import type { RecoveryCause } from "./recovery-contracts.js";

const lookTable = "bpmn_platform.instance_look";
const readingsTable = "bpmn_platform.instance_readings";
const silenceTable = "bpmn_platform.engine_silence";
const openInstances = "bpmn_platform.open_instances";
const registrationTables = ["bpmn_platform.operate_process_instances", "bpmn_platform.work_processes"] as const;
/** The last time that the tables take, as they take no number that JavaScript would round. */
const latest = String(Number.MAX_SAFE_INTEGER);

/** A range whose ends PostgreSQL learns only while it runs, for the reason of `anyKeySql`. */
const between = (value: string, from: string, to: string): string => `${value} BETWEEN (SELECT ${from}) AND (SELECT ${to})`;

/** What stands for a mark in `listed_mark` where there is none, as `severalMarks` does. Every mark of an instance has a colon in it. */
const Listed = { WithoutMark: "none", Missing: "missing" } as const;

/** The mark of an instance that runs no more: the list shows its last step by lacking it. */
export const endedMark = Listed.Missing;

/** The first pause before an instance is read again whose new mark the list does not show yet; it doubles up to the longest. */
const firstPauseMs = 5_000;
const longestPauseMs = 300_000;
const pausesUntilLongest = 7;

/** The first pause before an instance is read again of whose answer a part could not be used; it doubles up to `longestPauseMs`. */
const firstIncompletePauseMs = 1_000;
const incompletePausesUntilLongest = 10;

/** In its turn no instance is read again sooner, or a few instances would be asked without a pause. */
const turnForEachMs = 30_000;
/** For so long a step that the list lacks counts against all instances. One that the list has lost for good must not age the others for ever. */
const missedForAtMostMs = 600_000;
/** A look that began this long ago is late, as Temporal refuses its pages or something else keeps it, and so is a list that lacks a step for so long. */
const lookLateAfterMs = 30_000;
/** A silence that was this long was an outage and not one instance that never answers, whose question another one refutes sooner. */
const outageFromMs = 30_000;
/**
 * A page confirms an instance at rest in its own row only where nothing younger than this does. While looks are quick, the one row of the
 * whole look tells of all of them, and no other is written. Whatever a page leaves out waits for the end of its look. A look and its pause
 * then take no longer than this together, and the pause 5 seconds of it at least, so nothing at rest grows older than 29 seconds: a
 * server permits 30 unless it is set otherwise.
 */
const confirmedAnewAfterMs = 17_000;

const nowSql = "(SELECT floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint)";

/** A stored time after this one is from before the clock was put back. Less than a second a clock may be corrected at any time. */
const latestTimeSql = (now: string): string => `${now} + 1000`;

/** Whether the list, which shows the mark `shown` of an instance, still lacks the step that its stored reading `reading` told. */
const lacksSql = (shown: string, reading: string): string => {
  const [run, length] = [(mark: string) => `substr(${mark}, 1, strpos(${mark}, ':'))`, (mark: string) => `CAST(substr(${mark}, strpos(${mark}, ':') + 1) AS bigint)`];
  return `CASE
    WHEN ${shown} = ${reading}.read_mark THEN false
    WHEN ${shown} = COALESCE(${reading}.answered_mark, '${Listed.Missing}') THEN ${shown} NOT IN ('${Listed.WithoutMark}', '${severalMarks}')
    WHEN strpos(${shown}, ':') = 0 THEN false
    WHEN ${reading}.read_mark = '${endedMark}' THEN true
    WHEN strpos(${shown}, ${run(`${reading}.read_mark`)}) = 1 THEN ${length(shown)} < ${length(`${reading}.read_mark`)}
    ELSE strpos(${reading}.answered_mark, ':') > 0 AND strpos(${shown}, ${run(`${reading}.answered_mark`)}) = 1
  END`;
};

/** Since when it lacks a step, `NULL` where it lacks none. A list that moved on may show the earlier ones, so only the last one counts then. */
const lackingSinceSql = (shown: string, reading: string): string => `CASE WHEN ${lacksSql(shown, reading)}
  THEN CASE WHEN ${shown} = COALESCE(${reading}.answered_mark, '${Listed.Missing}') THEN ${reading}.unshown_since_epoch_ms ELSE ${reading}.told_since_epoch_ms END
END`;

/** Whether the instance of `column` is open, as a value and no join, so that PostgreSQL looks it up by its key for each row that it is asked for. */
export const isOpenSql = (column: string): string => `((SELECT open.process_instance_id FROM ${openInstances} AS open WHERE open.process_instance_id = ${column}) IS NOT NULL)`;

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

  async writePage(after: number | null, page: ListedPage): Promise<void> {
    await this.runtime.transaction(async (session) => { await recordPage(session, after, page); });
  }

  store(after: number | null, look: WholeLook, sinceMs: () => number): LookBeingStored {
    return new PostgresqlLookBeingStored(this.runtime, after, look, sinceMs);
  }
}

/**
 * Whether the row `stored` has what a page showed that was asked for after the one of `told`, as another recovery Worker may have: an older
 * page or look then changes nothing in it. A time to come is from before the clock was put back and counts for nothing.
 */
const hasNewerSql = (told: string): string =>
  `COALESCE(stored.listed_at_epoch_ms > ${told} AND stored.listed_at_epoch_ms <= ${latestTimeSql(nowSql)}, false)`;

/**
 * The stored readings of the instances that a look or a page tells of, as `told`, each with what it tells: `$1` to `$3` are the instances, `$4`
 * is when the look began, `$5` when the look or page was there. `among` is a condition over `stored` that holds for all of them.
 */
const toldSql = (among: string): string => `listed (process_instance_id, mark, listed_at_epoch_ms) AS (
    SELECT * FROM unnest($1::bytea[], $2::text[], $3::bigint[])
  ), told AS (
    SELECT stored.process_instance_id, listed.mark, listed.listed_at_epoch_ms, ${hasNewerSql("listed.listed_at_epoch_ms")} AS is_passed
    FROM ${readingsTable} AS stored JOIN listed ON listed.process_instance_id = stored.process_instance_id
    WHERE ${among}
  )`;

/** Since when the list lacks a step of any of these instances, `NULL` where it lacks none, by the newer of what is told and what is stored of each. */
const missedSinceSql = (among: string): string => `(
  SELECT min(since_epoch_ms) FROM (
    SELECT ${lackingSinceSql("newest.mark", "newest")} AS since_epoch_ms, newest.at_epoch_ms FROM (
      SELECT stored.*, CASE WHEN told.is_passed THEN stored.listed_mark ELSE told.mark END AS mark,
        CASE WHEN told.is_passed THEN stored.listed_at_epoch_ms ELSE told.listed_at_epoch_ms END AS at_epoch_ms
      FROM ${readingsTable} AS stored JOIN told ON told.process_instance_id = stored.process_instance_id
      WHERE (stored.read_at_epoch_ms <= CAST($5 AS bigint) OR told.is_passed) AND ${among}
    ) AS newest
  ) AS missed
  WHERE since_epoch_ms < at_epoch_ms AND since_epoch_ms > CAST($4 AS bigint) - ${String(missedForAtMostMs)}
)`;

/**
 * Stores in the rows of the readings what a look or a page tells that is new, `$6` being when the last whole look before it began. Of what
 * was read it shows what the engine had when the list last showed the instance unchanged, so from then on the reading is behind. A page that
 * was asked for before the instance was read may show less than the reading, so only the mark that was read is news in it, and the
 * next look tells the rest. Of an instance that the list shows twice with different marks only a whole look tells anything, which gives the
 * `slice` of its keys that the page is.
 */
async function tellReadings(session: Pick<PostgresqlSession, "query">, after: number | null, look: ListedPage, slice: Slice | null = null): Promise<void> {
  const isNews = `stored.listed_mark IS DISTINCT FROM told.mark
    AND (told.mark = stored.read_mark OR stored.read_at_epoch_ms NOT BETWEEN told.listed_at_epoch_ms AND CAST($5 AS bigint))`;
  const longAgo = `told.listed_at_epoch_ms - ${String(confirmedAnewAfterMs)}`;
  // One from before the clock was put back would count as a look of now once its time comes, so whoever sees the instance first writes it anew.
  const isAhead = `(stored.listed_mark = told.mark AND stored.listed_at_epoch_ms > ${latestTimeSql(nowSql)})`;
  const among = slice === null ? "true" : between("stored.process_instance_id", "$7::bytea", "$8::bytea");
  const isDue = slice !== null ? isNews : `CASE WHEN stored.listed_mark = '${severalMarks}' THEN false WHEN stored.listed_mark = told.mark THEN
      ${lackingSinceSql("told.mark", "stored")} < told.listed_at_epoch_ms OR (
        told.mark = stored.read_mark AND stored.read_at_epoch_ms < ${longAgo} AND COALESCE(stored.listed_at_epoch_ms < ${longAgo}, true)
        AND NOT EXISTS (SELECT 1 FROM ${lookTable} WHERE began_at_epoch_ms >= ${longAgo} AND began_at_epoch_ms <= ${latestTimeSql(nowSql)})
      )
    ELSE ${isNews} END`;
  await session.query({
    text: `
      WITH ${toldSql(among)}
      UPDATE ${readingsTable} AS stored
      SET listed_mark = told.mark,
          listed_at_epoch_ms = told.listed_at_epoch_ms,
          behind_since_epoch_ms = CASE
            WHEN told.mark = stored.read_mark THEN NULL
            WHEN stored.behind_since_epoch_ms IS NOT NULL THEN stored.behind_since_epoch_ms
            WHEN stored.listed_at_epoch_ms > stored.read_at_epoch_ms AND stored.listed_at_epoch_ms < told.listed_at_epoch_ms
              AND COALESCE(CAST($6 AS bigint) < stored.listed_at_epoch_ms, true) THEN stored.listed_at_epoch_ms
            WHEN stored.read_at_epoch_ms < CAST($6 AS bigint) AND CAST($6 AS bigint) < CAST($4 AS bigint) THEN CAST($6 AS bigint)
            ELSE stored.read_at_epoch_ms
          END,
          unshown_since_epoch_ms = CASE WHEN stored.listed_mark = told.mark THEN stored.unshown_since_epoch_ms ELSE ${lackingSinceSql("told.mark", "stored")} END
      FROM told
      WHERE stored.process_instance_id = told.process_instance_id AND ${among} AND NOT told.is_passed AND (${isAhead} OR (${isDue}))
    `,
    values: [...listedColumns(look), look.beganAtEpochMs, look.endedAtEpochMs, after, ...slice ?? []],
  });
}

/**
 * Stores what one page of the list tells of its own instances, in the caller's transaction, before the look is whole: what is new, and of
 * the unchanged ones that they were so when the page was asked for. That a step is lacking counts at once; that none is lacking only
 * a whole look can say, and so it does of an instance that is gone. The row of the look comes first here, too: of two that write at the same
 * time the second waits there, and only its later statements see what the first one stored.
 */
export async function recordPage(session: Pick<PostgresqlSession, "query">, after: number | null, page: ListedPage): Promise<void> {
  await holdLook(session);
  await session.query({
    text: `
      WITH ${toldSql("true")}, missed (since_epoch_ms) AS (SELECT ${missedSinceSql("true")})
      UPDATE ${lookTable} AS look
      SET unshown_since_epoch_ms = LEAST(look.unshown_since_epoch_ms, missed.since_epoch_ms),
          noted_since_epoch_ms = CASE WHEN look.noted_since_epoch_ms IS NOT NULL THEN LEAST(look.noted_since_epoch_ms, missed.since_epoch_ms) END
      FROM missed
      WHERE missed.since_epoch_ms IS NOT NULL
        AND (look.unshown_since_epoch_ms IS NULL OR missed.since_epoch_ms < look.unshown_since_epoch_ms OR missed.since_epoch_ms < look.noted_since_epoch_ms)
    `,
    values: [...listedColumns(page), page.beganAtEpochMs, page.endedAtEpochMs],
  });
  await tellReadings(session, after, page);
}

/** Whoever writes the row of the look and those of readings in one transaction begins with the former, or two of them could wait for each other for ever. */
async function holdLook(session: Pick<PostgresqlSession, "query">): Promise<void> {
  await session.query({ text: `INSERT INTO ${lookTable} (singleton) VALUES (true) ON CONFLICT (singleton) DO UPDATE SET singleton = true` });
}

/** The first and the last key of some neighbours among the stored readings. */
type Slice = readonly [first: Uint8Array, last: Uint8Array];

/**
 * So many stored readings one statement of a whole look sees at most. It neither grows with the open instances, as PostgreSQL ends a
 * statement after 5 seconds and the look would then fail each time, nor keeps others waiting for long.
 */
const sliceSize = 5_000;

/** So many events after which nothing will be read any more one look settles at most; the next ones go on with the rest. */
const settledAtOnce = 20_000;

/**
 * The next slice of the stored readings after the key `last`, in the order of their keys, those alone for which `which` holds. PostgreSQL
 * learns that key only while it runs: of one that it knew it may expect so many to follow that it reads the whole table.
 */
async function sliceAfter(session: Pick<PostgresqlSession, "query">, last: Uint8Array, columns: string, which: string): Promise<readonly Readonly<Record<string, unknown>>[]> {
  const { rows } = await session.query({
    text: `
      SELECT ${columns} FROM ${readingsTable} AS stored WHERE stored.process_instance_id > (SELECT $1::bytea) AND ${which}
      ORDER BY stored.process_instance_id LIMIT ${String(sliceSize)}
    `,
    values: [last],
  });
  return rows;
}

const keyOf = (row: Readonly<Record<string, unknown>> | undefined): Uint8Array => row!.process_instance_id as Uint8Array;

/**
 * What of a look is stored next: the news of its slices; that pages have to note what they learn from now on; nothing but the question
 * since when the list lacks a step; that there was this look; what has ended; what no reading will settle any more; nothing.
 */
type Part = "news" | "notes" | "missed" | "look" | "ended" | "owed" | "over";

type Place = Readonly<{
  part: Part;
  /** The last key of the slice before. */
  last: Uint8Array;
  /** The instances that the list does not show and of whose histories nothing has still to be read. Whether they have ended is for the registrations to say. */
  gone: readonly Uint8Array[];
  missedSinceEpochMs: number | null;
  isStored: boolean;
}>;

const firstKey = Buffer.alloc(0);

/**
 * Stores what a whole look at the engine's list tells of the stored readings. It goes through them in slices and compares them here, so that
 * an instance at rest costs no more than being read. A slice in which something is new has a transaction of its own, which holds the row
 * of the look for that long, as a page does. The row tells of this look only after the last one: one that ends before has told its news, as its
 * pages have, and no instance counts as unchanged for it.
 *
 * Then the readings of the instances that ended and that the list shows no more are deleted, with all that was stored of them. They stay
 * until then, so that whoever holds a copy of the readings can ask which of them have ended, and for as long as something of their histories
 * has still to be read. They are deleted together, as every such copy is read anew after each time that some were. What is left where this
 * ends before, the next look finds again.
 *
 * Temporal writes the list behind the instances and promises no limit, so an unchanged list alone proves nothing. While it lacks a step
 * that a reading told, no instance counts as unchanged since that reading. Only that step or a later one of the same instance ends this,
 * since Temporal writes the steps of different instances in no order: by the hash of the identity into shards, each with a queue of its
 * own, 512 tasks side by side, and a failed one again after a pause of up to 3 minutes (Server 1.31.0, `common/util.go` and
 * `service/history/queues/executable.go`, read on 2026-12-31). An instance that the list has lost for good ages alone after 10 minutes.
 */
class PostgresqlLookBeingStored implements LookBeingStored {
  #place: Place = { part: "news", last: firstKey, gone: [], missedSinceEpochMs: null, isStored: false };

  constructor(
    private readonly runtime: Pick<PostgresqlRuntime, "query" | "transaction">, private readonly after: number | null, private readonly look: WholeLook, private readonly sinceMs: () => number,
  ) {}

  get isStored(): boolean {
    return this.#place.isStored;
  }

  async next(): Promise<boolean> {
    const place = this.#place;
    const following = await this.#store(place);
    // An attempt that ran out may have gone on beside this one and been faster with the same part.
    if (this.#place === place) this.#place = following;
    return this.#place.part === "over";
  }

  async #store(place: Place): Promise<Place> {
    switch (place.part) {
      case "news": return await this.#storeNews(place);
      case "notes": {
        // What another look noted that was never stored to its end still counts, but as `missedSinceSql` has it only for so long.
        const noted = `CASE WHEN stored.noted_since_epoch_ms > CAST($2 AS bigint) - ${String(missedForAtMostMs)} THEN stored.noted_since_epoch_ms ELSE ${latest} END`;
        const isInTime = await this.#inTime("noted_since_epoch_ms", latest, noted, async () => undefined, [this.look.beganAtEpochMs]);
        return isInTime ? { ...place, part: "missed", last: firstKey } : { ...place, part: "over" };
      }
      case "missed": return await this.#askMissed(place);
      case "look": {
        const isStored = await this.#storeLook(place);
        return { ...place, isStored, part: !isStored ? "over" : place.gone.length === 0 ? "owed" : "ended" };
      }
      case "ended": {
        await this.runtime.transaction(async (session) => { await deleteEnded(session, place.gone.slice(0, sliceSize)); });
        const gone = place.gone.slice(sliceSize);
        return { ...place, gone, part: gone.length === 0 ? "owed" : "ended" };
      }
      case "owed":
        await this.runtime.transaction(async (session) => { await dropOwedReadingsOfEnded(session, isOpenSql, settledAtOnce); });
        return { ...place, part: "over" };
      case "over": return place;
    }
  }

  /** Writes `column` of the row of the look and whatever `run` does, as long as no other look was stored since the one that this one came after. */
  async #inTime(column: string, first: string, later: string, run: (session: PostgresqlSession) => Promise<void>, more: readonly unknown[] = []): Promise<boolean> {
    return await this.runtime.transaction(async (session) => {
      const { rowCount } = await session.query({
        text: `
          INSERT INTO ${lookTable} AS stored (${column}) VALUES (${first}) ON CONFLICT (singleton) DO UPDATE SET ${column} = ${later}
          WHERE stored.began_at_epoch_ms IS NOT DISTINCT FROM CAST($1 AS bigint)
        `,
        values: [this.after, ...more],
      });
      if (rowCount !== 1) return false;
      await run(session);
      return true;
    });
  }

  #toldOf(key: Uint8Array): ListedInstance {
    const processInstanceId = Buffer.from(key).toString("utf8");
    return this.look.listed.get(processInstanceId) ?? { processInstanceId, mark: Listed.Missing, listedAtEpochMs: this.look.beganAtEpochMs };
  }

  /**
   * What the list shows of these instances. It counts as there only by now: an instance that is read while the look is being stored may have
   * started after its page was asked for, and would else be one that the list lost.
   */
  #page(listed: readonly ListedInstance[]): ListedPage {
    return { beganAtEpochMs: this.look.beganAtEpochMs, endedAtEpochMs: this.look.endedAtEpochMs + this.sinceMs(), listed };
  }

  async #storeNews(place: Place): Promise<Place> {
    const columns = `stored.process_instance_id, stored.listed_mark, stored.listed_at_epoch_ms > ${latestTimeSql(nowSql)} AS is_ahead, stored.history_again_at_epoch_ms IS NULL AS is_read`;
    const rows = await sliceAfter(this.runtime, place.last, columns, "true");
    if (rows.length === 0) return { ...place, part: "notes" };
    const last = keyOf(rows.at(-1));
    const all = rows.map((row) => ({ row, told: this.#toldOf(keyOf(row)) }));
    const news = all.filter(({ row, told }) => (told.mark ?? Listed.WithoutMark) !== row.listed_mark || Boolean(row.is_ahead)).map(({ told }) => told);
    const isInTime = news.length === 0
      || await this.#inTime("singleton", "true", "true", async (session) => { await tellReadings(session, this.after, this.#page(news), [keyOf(rows[0]), last]); });
    if (!isInTime) return { ...place, part: "over" };
    const gone = all.filter(({ row, told }) => told.mark === Listed.Missing && Boolean(row.is_read)).map(({ row }) => keyOf(row));
    return { ...place, last, gone: gone.length === 0 ? place.gone : [...place.gone, ...gone], part: rows.length < sliceSize ? "notes" : "news" };
  }

  /**
   * Asks of the next instances whose readings are behind since when the list lacks a step of them, as it lacks none of any other. Very many
   * are behind after a restore of Temporal, so it holds up nobody for that, and what the pages of other Workers learn meanwhile they note.
   */
  async #askMissed(place: Place): Promise<Place> {
    const isBehind = "stored.behind_since_epoch_ms IS NOT NULL";
    const keys = (await sliceAfter(this.runtime, place.last, "stored.process_instance_id", isBehind)).map(keyOf);
    if (keys.length === 0) return { ...place, part: "look" };
    const last = keys.at(-1)!;
    const among = `${isBehind} AND ${between("stored.process_instance_id", "$6::bytea", "$7::bytea")}`;
    const page = this.#page(keys.map((key) => this.#toldOf(key)));
    const { rows: [row] } = await this.runtime.query({
      text: `WITH ${toldSql(among)} SELECT ${missedSinceSql(among)} AS since_epoch_ms`,
      values: [...listedColumns(page), page.beganAtEpochMs, page.endedAtEpochMs, keys[0]!, last],
    });
    const [before, since] = [place.missedSinceEpochMs, timeOrNull(row?.since_epoch_ms)];
    return { ...place, last, missedSinceEpochMs: before === null || since === null ? before ?? since : Math.min(before, since), part: keys.length < sliceSize ? "look" : "missed" };
  }

  async #storeLook({ missedSinceEpochMs }: Place): Promise<boolean> {
    return await this.#inTime("singleton", "true", "true", async (session) => {
      await session.query({
        text: `
          UPDATE ${lookTable}
          SET began_at_epoch_ms = CAST($1 AS bigint), rests_until_epoch_ms = CAST($2 AS bigint),
              unshown_since_epoch_ms = LEAST(CAST($3 AS bigint), NULLIF(noted_since_epoch_ms, ${latest})), noted_since_epoch_ms = NULL,
              put_back_at_epoch_ms = COALESCE(
                (SELECT max(older_since_epoch_ms) FROM bpmn_platform.operate_engine_population WHERE older_since_epoch_ms <= CAST($1 AS bigint)),
                CASE WHEN put_back_at_epoch_ms <= CAST($1 AS bigint) THEN put_back_at_epoch_ms END
              )
        `,
        values: [this.look.beganAtEpochMs, this.look.restsUntilEpochMs, missedSinceEpochMs],
      });
    });
  }
}

/** Deletes those of the readings `keys` whose instances have ended. Nothing here is a join, which PostgreSQL may carry out by comparing all with all where it expects few rows. */
async function deleteEnded(session: Pick<PostgresqlSession, "query">, keys: readonly Uint8Array[]): Promise<void> {
  await holdLook(session);
  const { rowCount: deleted } = await session.query({
    text: `
      DELETE FROM ${readingsTable} AS stored
      WHERE stored.process_instance_id = ANY ($1::bytea[]) AND stored.history_again_at_epoch_ms IS NULL AND NOT ${isOpenSql("stored.process_instance_id")}
    `,
    values: [keys],
  });
  if (deleted !== null && deleted > 0) {
    await session.query({ text: `UPDATE ${lookTable} SET deleted_readings = deleted_readings + CAST($1 AS bigint)`, values: [deleted] });
  }
}

function listedColumns({ listed }: ListedPage): readonly unknown[] {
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
  /** Up to when the stored history of the instance is known to be all of it, `null` where that is not known, and what a pause for its rest was last. */
  history: Readonly<{ isBehind: boolean; isWaiting: boolean; wholeUntilEpochMs: number | null; pauseMs: number }>;
}>;

export async function foundInstance(
  session: Pick<PostgresqlSession, "query">, processInstanceId: string, now: string = nowSql,
): Promise<InstanceBeforeReading> {
  const { rows: [row] } = await session.query({
    text: `
      SELECT clock.now_epoch_ms, reading.listed_mark, ${actionHeadsSql}, reading.history_whole_until_epoch_ms,
        reading.history_again_at_epoch_ms - reading.read_at_epoch_ms AS history_pause_ms,
        (SELECT fresh_at_epoch_ms FROM bpmn_platform.fresh_readings WHERE process_instance_id = $1) AS fresh_at_epoch_ms
      FROM (SELECT ${now} AS now_epoch_ms) AS clock LEFT JOIN ${readingsTable} AS reading ON reading.process_instance_id = $1
    `,
    values: [Buffer.from(processInstanceId, "utf8")],
  });
  const listed = row?.listed_mark ?? null;
  if (listed !== null && typeof listed !== "string") throw new TypeError("the listed mark of an instance is damaged");
  const wholeUntilEpochMs = timeOrNull(row?.history_whole_until_epoch_ms);
  return {
    nowEpochMs: time(row?.now_epoch_ms), listedMark: listed, actionHeads: { work: time(row?.work_action_head), operate: time(row?.operate_action_head) },
    history: { isBehind: wholeUntilEpochMs !== null, isWaiting: row?.history_pause_ms !== null && row?.history_pause_ms !== undefined, wholeUntilEpochMs: wholeUntilEpochMs ?? timeOrNull(row?.fresh_at_epoch_ms), pauseMs: Math.max(0, Number(row?.history_pause_ms ?? 0)) },
  };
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
  /** Whether a part of the answer could not be used. The instance is then read again after pauses that grow, and at once when something new is told. */
  incomplete: boolean;
  actionHeads: ActionHeads;
}>;

/** How many readings in a row the list did not catch up with, this one included. */
const readingsInVain = `CASE WHEN stored.listed_mark = excluded.read_mark THEN 0
  WHEN stored.answered_mark IS NOT DISTINCT FROM excluded.answered_mark THEN stored.readings_in_vain + 1 ELSE 1 END`;

const firstTold = "CASE WHEN CAST($3 AS text) IS NOT NULL THEN CAST($2 AS bigint) END";

/**
 * Stores that an instance was read, in the transaction that stores what was read of it and that ends the lease under which it was asked.
 * So the readings come in the order of the leases, and a clock that was put back keeps no newer one away.
 *
 * The engine's list is written behind the engine: a single step at most 871 ms later as far as it was measured, on SQLite visibility on
 * 2026-12-31. Of 4,500 starts within 68 seconds it had the last ones 91 seconds later, but nothing told apart whether the list was late,
 * the engine's Worker or the questions of that trial. Until the list shows the step it has a mark that is not the one that was read. So an
 * instance that was read for what the list shows is not read for it a second time at once, but after pauses that grow; anything else in
 * the list has it read at the next poll.
 */
export async function recordReading(session: Pick<PostgresqlSession, "query">, reading: InstanceReadingRecord): Promise<void> {
  await session.query({
    text: `
      INSERT INTO ${readingsTable} AS stored (
        process_instance_id, read_at_epoch_ms, read_mark, answered_mark, behind_since_epoch_ms, readings_in_vain, read_again_at_epoch_ms,
        look_again_at_epoch_ms, work_action_head, operate_action_head, incomplete_readings, complete_again_at_epoch_ms,
        told_since_epoch_ms, unshown_since_epoch_ms, schema_epoch
      ) VALUES (
        $1, CAST($2 AS bigint), $3, $4, CAST($2 AS bigint), 1, CAST($2 AS bigint) + ${String(firstPauseMs)},
        $5, $6, $7, CAST($8 AS integer), CASE WHEN CAST($8 AS integer) > 0 THEN CAST($2 AS bigint) + ${String(firstIncompletePauseMs)} END,
        ${firstTold}, ${firstTold}, ${String(platformSchemaEpoch)}
      )
      ON CONFLICT (process_instance_id) DO UPDATE
      SET told_since_epoch_ms = CASE
            WHEN stored.read_mark = excluded.read_mark AND stored.told_since_epoch_ms < excluded.told_since_epoch_ms THEN stored.told_since_epoch_ms
            ELSE excluded.told_since_epoch_ms
          END,
          unshown_since_epoch_ms = CASE
            WHEN stored.listed_mark = excluded.read_mark THEN NULL
            WHEN stored.unshown_since_epoch_ms < excluded.unshown_since_epoch_ms THEN stored.unshown_since_epoch_ms
            ELSE excluded.unshown_since_epoch_ms
          END,
          read_at_epoch_ms = excluded.read_at_epoch_ms, unanswered_since_epoch_ms = NULL, unsettled_attempts = 0,
          incomplete_readings = CASE WHEN excluded.incomplete_readings > 0 THEN stored.incomplete_readings + 1 ELSE 0 END,
          complete_again_at_epoch_ms = CASE
            WHEN excluded.incomplete_readings = 0 THEN NULL
            WHEN stored.incomplete_readings + 1 >= ${String(incompletePausesUntilLongest)} THEN excluded.read_at_epoch_ms + ${String(longestPauseMs)}
            ELSE excluded.read_at_epoch_ms + (${String(firstIncompletePauseMs)} << stored.incomplete_readings)
          END,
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
      reading.actionHeads.work, reading.actionHeads.operate, reading.incomplete ? 1 : 0,
    ],
  });
  await settleOwedReading(session, Buffer.from(reading.processInstanceId, "utf8"), reading.actionHeads);
}

/**
 * Stores that a question about an instance got no answer. What was read of it before stays, with its age; one that was never read is
 * told as one without an answer. `asked` is what `foundInstance` told before the question.
 *
 * Where the answer took a Worker of the engine, the engine itself counts as silent since the question, unless another instance was read
 * meanwhile. The first answer ends the silence (`endSilence`). Both take its row before that of any reading, or two of them could wait for each other.
 */
export async function recordUnanswered(
  session: Pick<PostgresqlSession, "query">, processInstanceId: string, { nowEpochMs, actionHeads }: Pick<InstanceBeforeReading, "nowEpochMs" | "actionHeads">,
): Promise<void> {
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
}

/**
 * Notes that a Worker of the engine answered. The items of `family` that an outage made wait for longer and longer are due at once then, or
 * a list with few instances would stay as old as the outage for minutes after it. So are the histories that wait.
 */
export async function endSilence(session: Pick<PostgresqlSession, "query">, family: string): Promise<void> {
  const { rows: [silence] } = await session.query({ text: `DELETE FROM ${silenceTable} RETURNING since_epoch_ms <= ${nowSql} - ${String(outageFromMs)} AS outage` });
  if (silence?.outage !== true) return;
  await session.query({
    text: "UPDATE bpmn_platform.recovery_leases SET next_attempt_at = statement_timestamp() WHERE family = $1 AND state = 'ready' AND next_attempt_at > statement_timestamp()",
    values: [family],
  });
  await session.query({ text: `UPDATE ${readingsTable} SET history_again_at_epoch_ms = ${nowSql} WHERE history_again_at_epoch_ms > ${nowSql}` });
}

/**
 * How far a reading brought the stored history of its instance: to all that the engine had, to a part of it, not further, or as far as it will
 * ever come, as the rest was given up.
 */
export type HistoryProgress = "whole" | "goesOn" | "stuck" | "givenUp";

/**
 * Notes the progress beside the reading that made it, in the same transaction; `before` is what `foundInstance` told. The rest of a history
 * is read at once while there is progress, and else after pauses that grow.
 */
export async function recordHistory(
  session: Pick<PostgresqlSession, "query">, processInstanceId: string, { nowEpochMs, history }: Pick<InstanceBeforeReading, "nowEpochMs" | "history">, progress: HistoryProgress,
): Promise<void> {
  const isWhole = progress === "whole";
  if ((isWhole && !history.isBehind) || (progress === "givenUp" && history.isBehind && !history.isWaiting)) return;
  const again = {
    whole: null, givenUp: null, goesOn: nowEpochMs, stuck: nowEpochMs + Math.min(longestPauseMs, Math.max(firstPauseMs, 2 * history.pauseMs)),
  }[progress];
  await session.query({
    text: `UPDATE ${readingsTable} SET history_whole_until_epoch_ms = CAST($2 AS bigint), history_again_at_epoch_ms = CAST($3 AS bigint) WHERE process_instance_id = $1`,
    values: [Buffer.from(processInstanceId, "utf8"), isWhole ? null : history.wholeUntilEpochMs ?? 0, again],
  });
}

/**
 * Ends the waiting for the rest of a history of which nothing more will come: of a released instance, or one whose missing steps were given up. Nobody
 * would be asked about it any more, but it would be offered for ever, and its reading stay for ever. The next whole look deletes that.
 */
export async function endHistory(session: Pick<PostgresqlSession, "query">, processInstanceId: string): Promise<void> {
  await session.query({
    text: `UPDATE ${readingsTable} SET history_again_at_epoch_ms = NULL WHERE process_instance_id = $1 AND history_again_at_epoch_ms IS NOT NULL`,
    values: [Buffer.from(processInstanceId, "utf8")],
  });
}

/**
 * Whether all that `reading` still waits for is the rest of a history, of an instance that the engine's list names no more. That may never come, as of
 * one that was ended outside the engine and can be read no more, which is asked for again for ever.
 */
export function waitsForHistoryAloneSql(reading: string): string {
  return `(${reading}.history_again_at_epoch_ms IS NOT NULL AND ${reading}.listed_mark = '${Listed.Missing}')`;
}

/** Whether the rest of the history of the instance of `reading` has to be read now, as a condition over its row. */
export function isHistoryDueSql(reading: string, now: string = nowSql): string {
  return `(${between(`${reading}.history_again_at_epoch_ms`, "0", now)} OR ${between(`${reading}.history_again_at_epoch_ms`, `${now} + ${String(longestPauseMs + 1)}`, latest)})`;
}

/**
 * Up to when the stored history of the instance `instance` is known to be all that the engine had, as an expression: as long as the reading
 * holds that it was stored with, or shorter where that reading told more of it than is stored. `NULL` where nobody knows.
 */
export function historyConfirmedAtSql(instance: string): string {
  return `(
    SELECT CASE WHEN reading.history_whole_until_epoch_ms < fresh.fresh_at_epoch_ms THEN reading.history_whole_until_epoch_ms ELSE fresh.fresh_at_epoch_ms END
    FROM ${readingsTable} AS reading JOIN bpmn_platform.fresh_readings AS fresh ON fresh.process_instance_id = reading.process_instance_id
    WHERE reading.process_instance_id = ${instance}.process_instance_id
  )`;
}

/**
 * The open instances to be read now, as `candidate_key`: the `news` of them, and those to be read `again`, of which there may be all at once.
 * Each reason is a SELECT of its own over an index that holds little besides what is
 * due, so that an instance at rest costs nothing, and neither does one that ended and was read since. The news are
 *
 * - what the row of the reading says by itself (`due_at_epoch_ms`, which PostgreSQL calculates): one that was never answered, or not whole and
 *   whose pause is over, one of which the list shows another mark than was read and answered, or the same for longer than its pause, and
 *   one whose time to look again has come;
 * - a registration of which no reading stored its part yet: one that was never read, or the second of a start;
 * - an action that was committed for it since, or may have been.
 *
 * To be read again is an instance with a reading from before Temporal was put back, from before the clock was, or of another release.
 *
 * Whoever learns something writes his own row alone and never has to say that the instance is due. A pause whose end the clock has lost
 * counts as over as soon as its reading is one of a time to come.
 *
 * Without the OFFSET, PostgreSQL may walk all instances in the order of the page that is made of this, to spare the sorting: that reads
 * everything just when nothing is due. Each index has a range, and both ends of each range are given and told late, for a similar reason (`anyKeySql`).
 */
export function dueReadingsSql(which: "news" | "again", now: string = nowSql): string {
  const ofReading = (column: string, from: string, to: string): string =>
    `SELECT reading.process_instance_id AS candidate_key FROM ${readingsTable} AS reading WHERE ${between(`reading.${column}`, from, to)}`;
  const before = (since: string): string => ofReading("read_at_epoch_ms", "0", `(SELECT ${since} - 1 WHERE ${since} <= ${latestTimeSql(now)})`);
  const reasons = which === "news" ? [
    ofReading("due_at_epoch_ms", "0", now),
    ...registrationTables.map((table) => `SELECT process_instance_id AS candidate_key FROM ${table} WHERE NOT has_part AND observation IN ('active', 'indeterminate') AND ${anyKeySql("process_instance_id")}`),
    ...owedReadingsSql,
  ] : [
    ofReading("read_at_epoch_ms", `${latestTimeSql(now)} + 1`, latest),
    before("(SELECT older_since_epoch_ms FROM bpmn_platform.operate_engine_population)"),
    before(`(SELECT put_back_at_epoch_ms FROM ${lookTable})`),
    ofReading("schema_epoch", "1", String(platformSchemaEpoch - 1)),
    ofReading("schema_epoch", String(platformSchemaEpoch + 1), "2147483647"),
  ];
  const [first, ...others] = reasons.map((reason) => `SELECT candidate_key FROM (${reason} OFFSET 0) AS reason`);
  return `SELECT candidate_key FROM (${others.reduce((all, reason) => `${all} UNION ${reason}`, first!)}) AS due WHERE ${isOpenSql("due.candidate_key")}`;
}

/**
 * Without the instances that `family` has an attempt at under way, or that the last one of settled nothing of: those wait for their pause in
 * their lease, and `unsettledReadingsSql` has them.
 */
export function withoutAttemptSql(text: string, family: string): string {
  return `SELECT candidate_key FROM (${text}) AS found WHERE (
    SELECT lease.item_key FROM bpmn_platform.recovery_leases AS lease WHERE lease.family = '${family}' AND lease.item_key = found.candidate_key AND lease.attempt_count > 0
  ) IS NULL`;
}

const milliseconds = (ms: number): string => `interval '${String(ms)} milliseconds'`;

/**
 * The open instances whose last attempt settled nothing and whose pause, or the lease of a Worker that ended, is over, the longest first. The limit
 * is `$1`. `longestWaitMs` is how far ahead the time of a lease row can be (`longestLeaseWaitMs`).
 */
export function unsettledReadingsSql(family: string, longestWaitMs: number = longestBackoffMs): string {
  // Each part follows `recovery_leases_tried_idx`, which holds none of those that were listed and never tried: while the engine answers nobody, they
  // gather by the thousand. In that index a row has only one of the two times. Sorted by one of them alone, a part would not follow it:
  // PostgreSQL does not see that an index is in the order of its next column where this one is NULL.
  // The family is given as a list. PostgreSQL then takes it to have more rows than one state of it has, also while the table was last
  // analyzed almost empty, as it mostly is, and so follows that index and not the primary key, by which it would read every lease of the family.
  // What is from before the clock was put back stands at the other end of the index, so it is looked for by itself (`leaseDueAtSql`).
  const part = (name: string, state: string, at: string, other: string, since: string, isOver: string): string => `SELECT candidate_key, since FROM (
    SELECT lease.item_key AS candidate_key, ${since} AS since FROM bpmn_platform.recovery_leases AS lease
    WHERE lease.family = ANY ((SELECT ARRAY['${family}'])::text[]) AND lease.state = '${state}' AND lease.${other} IS NULL AND lease.${at} ${isOver} AND lease.attempt_count > 0 AND ${isOpenSql("lease.item_key")}
    ORDER BY lease.family, lease.state, lease.next_attempt_at, lease.lease_expires_at LIMIT $1
  ) AS ${name}`;
  const parts = ([["ready", "next_attempt_at", "lease_expires_at"], ["leased", "lease_expires_at", "next_attempt_at"]] as const).flatMap(([state, at, other]) => [
    part(state, state, at, other, `lease.${at}`, "<= statement_timestamp()"),
    part(`${state}_before`, state, at, other, "to_timestamp(0)", `> statement_timestamp() + ${milliseconds(longestWaitMs)}`),
  ]);
  return `SELECT candidate_key FROM (${parts.reduce((all, each) => `${all} UNION ALL ${each}`)}) AS unsettled ORDER BY since LIMIT $1`;
}

/**
 * The turn through all instances, as `candidate_key`: the open instances that were read longest ago, although nothing is told of them, as
 * Temporal's list may lack a step without a sign of it. `InstanceReading` keeps the pace. An instance has its turn 30 seconds after its
 * reading at the earliest, and at once while nothing else shows how things are: while the engine is silent, and while the look at its list
 * or the list itself is late. One whose question waits for its next attempt is passed over, so that a silent engine is asked about
 * another one. The limit is `$1`, and `longestWaitMs` is as for `unsettledReadingsSql`.
 *
 * The lease is looked up by key and not left out with NOT EXISTS: where about as many items have a lease as instances are open, PostgreSQL
 * expects that hardly any instance remains then, and goes through all of them instead of stopping at the limit.
 */
export function longestUnreadSql(family: string, now: string = nowSql, longestWaitMs: number = longestBackoffMs): string {
  return `
    SELECT reading.process_instance_id AS candidate_key
    FROM ${readingsTable} AS reading
    WHERE ${isOpenSql("reading.process_instance_id")}
      AND (
        SELECT lease.item_key FROM bpmn_platform.recovery_leases AS lease
        WHERE lease.family = '${family}' AND lease.item_key = reading.process_instance_id
          AND (${leaseDueAtSql("lease", milliseconds(longestWaitMs), "statement_timestamp()")} <= statement_timestamp()) IS NOT TRUE
      ) IS NULL
      AND (
        reading.read_at_epoch_ms <= ${now} - ${String(turnForEachMs)}
        OR EXISTS (SELECT 1 FROM ${silenceTable})
        OR NOT EXISTS (
          SELECT 1 FROM ${lookTable}
          WHERE began_at_epoch_ms > ${now} - ${String(lookLateAfterMs)} AND COALESCE(unshown_since_epoch_ms, began_at_epoch_ms) > ${now} - ${String(lookLateAfterMs)}
        )
      )
    ORDER BY reading.read_at_epoch_ms LIMIT $1
  `;
}

/**
 * Takes the readings that the turn through all instances has open by now, one for each `pauseMs` since it last went on and `atMost` at
 * once, for this Worker alone. It goes on without any look, as while Temporal refuses its list.
 */
export async function takeTurns(session: Pick<PostgresqlSession, "query">, { pauseMs, atMost }: Readonly<{ pauseMs: number; atMost: number }>, now: string = nowSql): Promise<number> {
  const { rows: [row] } = await session.query({ text: `SELECT ${now} AS now_epoch_ms, (SELECT turn_at_epoch_ms FROM ${lookTable}) AS turn_at_epoch_ms` });
  const [nowEpochMs, before] = [time(row?.now_epoch_ms), timeOrNull(row?.turn_at_epoch_ms)];
  // One of a time to come is from before the clock was put back.
  const open = before === null || before > nowEpochMs ? atMost : Math.min(atMost, Math.floor((nowEpochMs - before) / pauseMs));
  if (open === 0) return 0;
  const { rowCount } = await session.query({
    text: `
      INSERT INTO ${lookTable} AS stored (turn_at_epoch_ms) VALUES (CAST($1 AS bigint))
      ON CONFLICT (singleton) DO UPDATE SET turn_at_epoch_ms = excluded.turn_at_epoch_ms WHERE stored.turn_at_epoch_ms IS NOT DISTINCT FROM CAST($2 AS bigint)
    `,
    values: [open === atMost || before === null ? nowEpochMs : before + open * pauseMs, before],
  });
  return rowCount === 1 ? open : 0;
}

/**
 * What a list has to know of all readings together, as one row: `has_begun` is whether any Worker ever read anything, and
 * `last_answer_at_epoch_ms` when the engine is known to have told something last, which is the last look or a page of one while it answers. Where every
 * time is one to come, nobody knows it, but then each open instance counts as one that was not read (`fresh_readings`).
 */
export const readingsContextSql = `
  SELECT
    clock.now_epoch_ms,
    look.began_at_epoch_ms IS NOT NULL OR EXISTS (SELECT 1 FROM ${readingsTable} WHERE read_at_epoch_ms IS NOT NULL) AS has_begun,
    COALESCE(silence.since_epoch_ms, GREATEST(CASE WHEN look.began_at_epoch_ms <= ${latestTimeSql("clock.now_epoch_ms")} THEN look.began_at_epoch_ms END, last.read_at_epoch_ms,
      (SELECT max(listed_at_epoch_ms) FROM ${readingsTable} WHERE listed_at_epoch_ms <= ${latestTimeSql(nowSql)})), clock.now_epoch_ms) AS last_answer_at_epoch_ms,
    COALESCE(look.deleted_readings, 0) AS deleted_readings,
    ${actionHeadsSql}
  FROM (SELECT ${nowSql} AS now_epoch_ms) AS clock
  CROSS JOIN (SELECT max(read_at_epoch_ms) AS read_at_epoch_ms FROM ${readingsTable} WHERE read_at_epoch_ms <= ${latestTimeSql(nowSql)}) AS last
  LEFT JOIN ${lookTable} AS look ON look.singleton
  LEFT JOIN ${silenceTable} AS silence ON silence.singleton
`;

/** How many instances are read again though their mark stays: with an Activity under way or waiting for its Worker, or a time its engine named. */
export const withActivitiesSql = `SELECT count(*) AS instances FROM ${readingsTable} WHERE look_again_at_epoch_ms IS NOT NULL`;

/**
 * Up to when a stored reading is known to hold where the steps that wait belong to it, over the reading `reading` and its row
 * `fresh` of `fresh_readings`: an Activity changes without a step, and a step begins to wait for the instance's earlier Signals
 * without one, so while the reading has a time to look again the list tells nothing of it.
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
 * Stores a reading with all its parts in the caller's transaction, or nothing of it, `false`, where one of them is out of date: it then stays due.
 * The registrations are locked first and in the order of `parts`, as whoever commits an action locks them.
 */
export async function storeReading(session: PostgresqlSession, reading: Omit<InstanceReadingRecord, "incomplete">, parts: readonly InstancePart[], isWhole: boolean): Promise<boolean> {
  for (const part of parts) if (!await part.lock(session, reading.actionHeads)) return false;
  await recordReading(session, { ...reading, incomplete: !isWhole });
  for (const part of parts) await part.store(session, reading.readAtEpochMs);
  return true;
}

/** So many attempts in a row that settled nothing show that the instance is at fault. One alone may have met a Worker that was stopped. */
export const unsettledAttemptsAtFault = 2;

/**
 * Notes that an attempt at an instance settled nothing, as its Worker ended or the database refused what it wrote, and returns how many
 * did so in a row. From `unsettledAttemptsAtFault` on it stores `parts` as well, which tell the instance as unreadable, so that somebody
 * learns of one that never can be read; `atLeast` counts for more where one attempt is proof enough. The instance stays due.
 */
export async function storeUnsettled(
  session: PostgresqlSession, processInstanceId: string, { nowEpochMs, actionHeads }: Pick<InstanceBeforeReading, "nowEpochMs" | "actionHeads">, parts: readonly InstancePart[], atLeast = 1,
): Promise<number> {
  for (const part of parts) if (!await part.lock(session, actionHeads)) return 0;
  const { rows: [row] } = await session.query({
    text: `
      INSERT INTO ${readingsTable} AS stored (process_instance_id, unsettled_attempts, work_action_head, operate_action_head, schema_epoch)
      VALUES ($1, CAST($2 AS integer), $3, $4, ${String(platformSchemaEpoch)})
      ON CONFLICT (process_instance_id) DO UPDATE
      SET unsettled_attempts = CASE WHEN stored.unsettled_attempts + 1 < excluded.unsettled_attempts THEN excluded.unsettled_attempts ELSE stored.unsettled_attempts + 1 END,
          incomplete_readings = CASE WHEN stored.incomplete_readings = 0 THEN 1 ELSE stored.incomplete_readings END, complete_again_at_epoch_ms = NULL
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
