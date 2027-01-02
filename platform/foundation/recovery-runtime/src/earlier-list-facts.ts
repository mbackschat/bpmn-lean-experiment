/** As it was at fe587f10e3, before the cure. It is on this branch alone, so that both can be measured on the same computer. */
import { currentListSizes, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { AgeOfReadings, PublicAgedReadings } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { EarlierHeldReading } from "./earlier-held-reading.js";
import { joinByKeySql } from "./join-by-key.js";
import { anyKeySql, committedSinceReadSql, decodeLaterActions, endsInstance, laterActionsValueSql, onlyCompletesTasks } from "./later-actions.js";
import { isReadSql, latestTimeSql, nowSql } from "./reading-clock.js";

/** The tables of the module whose list it is: the registrations, and what the last reading of each instance told for this list. */
type ListTables = Readonly<{ registrations: string; part: string }>;

/** So many instances are counted of one cause. A number above it only says that there are more, and not how many. */
const { countedInstances } = currentListSizes;

/** An open instance that the list lacks for a failure, with the row of its registration. */
type FailedInstance = Readonly<{ cause: UnreadCause; sinceEpochMs: number; registration: PostgresqlRow }>;

export type EarlierListFacts = Pick<AgeOfReadings, "askedAtMs" | "nowEpochMs"> & Readonly<{
  /** No instance that the list has changed between this time and its reading. */
  observedAfterEpochMs: number;
  aged: PublicAgedReadings | null;
  /** Since when every open instance that was read has been asked itself, `null` where none was. */
  everyInstanceAskedSinceEpochMs: number | null;
  /** How many open instances were not read yet, without those that the engine did not answer about. */
  notReadYet: number;
  failed: readonly FailedInstance[];
}>;

/** What was done with instances since they were read: the ones that it ended, and how many were not read since and since when. */
type ActedOn = Readonly<{
  ended: ReadonlySet<string>;
  causes: readonly Readonly<{ cause: typeof UnreadCause.NotReadYet | typeof UnreadCause.TaskCompleted; processInstances: number; sinceEpochMs: number }>[];
}>;

/** While the looks at the engine's list stand still every open instance is old, and only reading through all of them tells how old. So often that is done, and no look waits for it. */
const wholeEveryMs = 30_000;

/**
 * What a list tells beside its entries: how old it is, and which instances it lacks. Each number comes from an index that holds only the instances
 * that it is about, so nothing of it grows with the instances that are open and at rest.
 *
 * An instance that the engine's list shows as it was read is as new as the last look at that list. So while the look itself is young enough,
 * only the instances can be too old of which the list has shown another step since.
 */
export class EarlierListFactsReader {
  readonly #whole: EarlierHeldReading<WholeAge>;
  /** How many instances are open, which only a list with old ones says. */
  readonly #open: EarlierHeldReading<number>;

  constructor(private readonly options: ListTables & Readonly<{ runtime: Pick<PostgresqlRuntime, "query">; maxAgeMs: number; reportFailure: (error: unknown) => void }>) {
    const { runtime, maxAgeMs, registrations, reportFailure } = options;
    this.#whole = new EarlierHeldReading({
      read: async () => {
        const { rows: [row] } = await runtime.query({ text: wholeSql(options), values: [maxAgeMs] });
        return { aged: Number(row!.aged), oldestEpochMs: timeOrNull(row!.oldest_epoch_ms), lastListedEpochMs: timeOrNull(row!.last_listed_at_epoch_ms) };
      },
      heldForMs: wholeEveryMs, reportFailure,
    });
    this.#open = new EarlierHeldReading({
      read: async () => Number((await runtime.query({ text: `SELECT count(*) AS open_instances FROM ${registrations} AS process WHERE ${isOpen}` })).rows[0]!.open_instances),
      heldForMs: wholeEveryMs, reportFailure,
    });
  }

  /** `null` before a recovery Worker has read anything, when there is nothing to tell of any instance. */
  async read(): Promise<EarlierListFacts | null> {
    const { runtime, maxAgeMs } = this.options;
    const askedAtMs = performance.now();
    const { rows: [state] } = await runtime.query({ text: stateSql(this.options) });
    if (state?.has_begun !== true) return null;
    const [nowEpochMs, silentSinceEpochMs] = [Number(state.now_epoch_ms), timeOrNull(state.silent_since_epoch_ms)];
    const [lookedAtEpochMs, lastReadEpochMs, firstReadEpochMs] = [timeOrNull(state.looked_at_epoch_ms), timeOrNull(state.last_read_at_epoch_ms), timeOrNull(state.first_read_at_epoch_ms)];
    const isOld = (epochMs: number): boolean => nowEpochMs - epochMs > maxAgeMs;
    // None of the instances at rest is older than this, which is what the view `fresh_readings` calculates for each of them.
    const atRestUntilEpochMs = earliest(latestOf(firstReadEpochMs, earliest(lookedAtEpochMs, timeOrNull(state.unshown_since_epoch_ms))), silentSinceEpochMs);

    let lastListedEpochMs: number | null = null;
    let age: Readonly<{ aged: number; oldestEpochMs: number | null }> = { aged: 0, oldestEpochMs: null };
    if (firstReadEpochMs !== null && atRestUntilEpochMs !== null) {
      if (isOld(atRestUntilEpochMs)) {
        // Until all ages are read for the first time all instances are told as old, as they are but for those that were read one by one meanwhile.
        const whole = this.#whole.look() ?? { aged: await this.#open.need(), oldestEpochMs: atRestUntilEpochMs, lastListedEpochMs: null };
        [age, lastListedEpochMs] = [whole, whole.lastListedEpochMs];
      } else {
        const { rows: [behind] } = await runtime.query({ text: behindSql(this.options), values: [maxAgeMs] });
        age = { aged: Number(behind!.aged), oldestEpochMs: earliest(atRestUntilEpochMs, timeOrNull(behind!.oldest_epoch_ms)) };
      }
    }
    const lastReadingEpochMs = Math.min(nowEpochMs, silentSinceEpochMs ?? latestOf(lookedAtEpochMs, lastReadEpochMs, lastListedEpochMs) ?? nowEpochMs);
    const { rows } = await runtime.query({ text: lackedSql(this.options) });
    const isFailure = ({ cause }: PostgresqlRow) => cause !== UnreadCause.NotReadYet;
    return {
      nowEpochMs, askedAtMs, observedAfterEpochMs: earliest(lastReadingEpochMs, age.oldestEpochMs) ?? lastReadingEpochMs,
      aged: age.aged === 0 || age.oldestEpochMs === null ? null : {
        processInstances: age.aged, ofProcessInstances: Math.max(age.aged, await this.#open.need()), oldestEpochMs: age.oldestEpochMs,
        nothingReadSinceEpochMs: isOld(lastReadingEpochMs) ? lastReadingEpochMs : null,
      },
      everyInstanceAskedSinceEpochMs: firstReadEpochMs,
      notReadYet: rows.reduce((sum, row) => isFailure(row) ? sum : sum + Number(row.process_instances), 0),
      failed: rows.filter(isFailure).map((row) => ({ cause: row.cause as UnreadCause, sinceEpochMs: Math.min(nowEpochMs, timeOrNull(row.since_epoch_ms) ?? nowEpochMs), registration: row })),
    };
  }

  /** What was done with instances since they were read. It changes with every task that somebody completes, so it is asked with each look. */
  async actedOn(): Promise<ActedOn> {
    const { rows } = await this.options.runtime.query({ text: actedOnSql(this.options) });
    const ended = new Set<string>();
    const since = new Map<typeof UnreadCause.NotReadYet | typeof UnreadCause.TaskCompleted, number[]>();
    for (const row of rows) {
      const later = decodeLaterActions(row.later_actions);
      if (later.length === 0) continue;
      if (endsInstance(later)) ended.add(Buffer.from(row.process_instance_id as Uint8Array).toString());
      const cause = onlyCompletesTasks(later) ? UnreadCause.TaskCompleted : UnreadCause.NotReadYet;
      since.set(cause, [...since.get(cause) ?? [], Number(row.fresh_at_epoch_ms)]);
    }
    return { ended, causes: [...since].map(([cause, times]) => ({ cause, processInstances: times.length, sinceEpochMs: times.reduce((first, epochMs) => Math.min(first, epochMs)) })) };
  }

  /** Waits for what is being read beside the looks. */
  async settled(): Promise<void> {
    await Promise.all([this.#whole.settled(), this.#open.settled()]);
  }
}

type WholeAge = Readonly<{ aged: number; oldestEpochMs: number | null; lastListedEpochMs: number | null }>;

const timeOrNull = (value: unknown): number | null => value === null || value === undefined ? null : Number(value);
const known = (times: readonly (number | null)[]): readonly number[] => times.filter((time) => time !== null);
const earliest = (...times: readonly (number | null)[]): number | null => known(times).length === 0 ? null : Math.min(...known(times));
const latestOf = (...times: readonly (number | null)[]): number | null => known(times).length === 0 ? null : Math.max(...known(times));

const readings = "bpmn_platform.instance_readings";
const look = "bpmn_platform.instance_look";
const latest = latestTimeSql(nowSql);
const isOpen = "process.observation IN ('active', 'indeterminate')";
const registration = "process.process_instance_id, process.public_instance_json, process.work_locator, process.observation";

/** That the list has what the reading `reading` told: its instance is open and the part for this list could be used. Both are looked up by their keys. */
const isListed = ({ registrations, part }: ListTables): string => `
  (SELECT process.process_instance_id FROM ${registrations} AS process WHERE process.process_instance_id = reading.process_instance_id AND ${isOpen}) IS NOT NULL
    AND COALESCE((SELECT part.unread_cause IS NULL FROM ${part} AS part WHERE part.process_instance_id = reading.process_instance_id), false)
`;

const stateSql = (tables: ListTables): string => `
  SELECT ${nowSql} AS now_epoch_ms,
    EXISTS (SELECT 1 FROM ${look} WHERE began_at_epoch_ms IS NOT NULL) OR EXISTS (SELECT 1 FROM ${readings} WHERE read_at_epoch_ms IS NOT NULL) AS has_begun,
    (SELECT began_at_epoch_ms FROM ${look} WHERE began_at_epoch_ms <= ${latest}) AS looked_at_epoch_ms,
    (SELECT unshown_since_epoch_ms FROM ${look}) AS unshown_since_epoch_ms,
    (SELECT since_epoch_ms FROM bpmn_platform.engine_silence) AS silent_since_epoch_ms,
    (SELECT max(read_at_epoch_ms) FROM ${readings} WHERE read_at_epoch_ms <= ${latest}) AS last_read_at_epoch_ms,
    (SELECT reading.read_at_epoch_ms FROM ${readings} AS reading WHERE reading.read_at_epoch_ms <= ${latest} AND ${isListed(tables)} ORDER BY reading.read_at_epoch_ms LIMIT 1) AS first_read_at_epoch_ms
`;

/** Of the instances of which the engine's list has shown another step than was read: how many are older than `$1` and how old the oldest is. */
const behindSql = (tables: ListTables): string => `
  SELECT count(*) FILTER (WHERE reading.behind_since_epoch_ms < ${nowSql} - $1::bigint) AS aged, min(reading.behind_since_epoch_ms) AS oldest_epoch_ms
  FROM ${readings} AS reading
  WHERE reading.behind_since_epoch_ms IS NOT NULL AND ${anyKeySql("reading.process_instance_id")} AND reading.read_at_epoch_ms <= ${latest} AND ${isListed(tables)}
`;

/** The same of all instances that the list has. */
const wholeSql = ({ registrations, part }: ListTables): string => `
  SELECT count(*) FILTER (WHERE fresh.fresh_at_epoch_ms < ${nowSql} - $1::bigint) AS aged, min(fresh.fresh_at_epoch_ms) AS oldest_epoch_ms,
    (SELECT max(listed_at_epoch_ms) FROM ${readings} WHERE listed_at_epoch_ms <= ${latest}) AS last_listed_at_epoch_ms
  FROM ${registrations} AS process
  JOIN bpmn_platform.fresh_readings AS fresh ON fresh.process_instance_id = process.process_instance_id
  JOIN ${part} AS part ON part.process_instance_id = process.process_instance_id AND part.unread_cause IS NULL
  WHERE ${isOpen}
`;

/**
 * The open instances that the list lacks, by why. A reading of a time to come counts as none (`isReadSql`). Each cause has at most
 * `countedInstances` and one more, and the failures come with their registrations, of which the list names some.
 */
const lackedSql = ({ registrations, part }: ListTables): string => {
  const counted = String(countedInstances + 1);
  const registrationOf = (row: string) => joinByKeySql(registrations, "process", `process.process_instance_id = ${row}.process_instance_id`);
  const neverAnswered = `
    SELECT '${UnreadCause.Unanswered}' AS cause, 1 AS process_instances, reading.unanswered_since_epoch_ms AS since_epoch_ms, ${registration}
    FROM ${readings} AS reading ${registrationOf("reading")}
    WHERE reading.read_at_epoch_ms IS NULL AND reading.unanswered_since_epoch_ms IS NOT NULL AND ${isOpen} LIMIT ${counted}
  `;
  // A range, for the reason of `anyKeySql`: PostgreSQL would take a third of all readings to be of a time to come and go through them.
  const ofTimeToCome = `
    SELECT CASE WHEN reading.unanswered_since_epoch_ms IS NULL THEN '${UnreadCause.NotReadYet}' ELSE '${UnreadCause.Unanswered}' END, 1, reading.unanswered_since_epoch_ms, ${registration}
    FROM ${readings} AS reading ${registrationOf("reading")}
    WHERE reading.read_at_epoch_ms BETWEEN (SELECT ${latest} + 1) AND (SELECT ${String(Number.MAX_SAFE_INTEGER)}) AND ${isOpen}
      AND COALESCE((SELECT part.unread_cause IS NULL FROM ${part} AS part WHERE part.process_instance_id = reading.process_instance_id), true) LIMIT ${counted}
  `;
  // One that was registered anew after its registration was lost is due like any without a part, but the list has what was read of it before.
  // At most twice as many are looked at, or a silent engine would have all of them read here to find that each has gone unanswered.
  const notReadYet = `
    SELECT '${UnreadCause.NotReadYet}', count(*), NULL::bigint, NULL::bytea, NULL::text, NULL::bytea, NULL::text
    FROM (
      SELECT process.process_instance_id FROM ${registrations} AS process WHERE NOT process.has_part AND ${isOpen} AND ${anyKeySql("process.process_instance_id")} LIMIT ${String(2 * countedInstances + 2)}
    ) AS process
    ${joinByKeySql(readings, "reading", "reading.process_instance_id = process.process_instance_id")}
    WHERE (${isReadSql("reading")} OR (reading.read_at_epoch_ms IS NULL AND reading.unanswered_since_epoch_ms IS NULL))
      AND (SELECT part.process_instance_id FROM ${part} AS part WHERE part.process_instance_id = process.process_instance_id) IS NULL
  `;
  const notUsed = ([UnreadCause.Unknown, UnreadCause.Unreadable] as const).map((cause) => `
    SELECT part.unread_cause, 1, part.unread_since_epoch_ms, ${registration}
    FROM ${part} AS part ${registrationOf("part")}
    WHERE part.unread_cause = '${cause}' AND ${isOpen} ORDER BY part.unread_since_epoch_ms LIMIT ${counted}
  `);
  return [neverAnswered, ofTimeToCome, notReadYet, ...notUsed].map((select) => `SELECT * FROM (${select}) AS lacked`).reduce((all, select) => `${all} UNION ALL ${select}`);
};

const actedOnSql = (tables: ListTables): string => `
  SELECT owed.candidate_key AS process_instance_id, ${laterActionsValueSql("reading")} AS later_actions, fresh.fresh_at_epoch_ms
  FROM (${committedSinceReadSql(countedInstances + 1)}) AS owed
  ${joinByKeySql(readings, "reading", "reading.process_instance_id = owed.candidate_key")}
  ${joinByKeySql("bpmn_platform.fresh_readings", "fresh", "fresh.process_instance_id = owed.candidate_key")}
  WHERE fresh.fresh_at_epoch_ms IS NOT NULL AND ${isListed(tables)}
`;
