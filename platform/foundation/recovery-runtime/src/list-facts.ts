import { currentListSizes, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { AgeOfReadings, PublicAgedReadings } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";

import { HeldReading } from "./held-reading.js";
import { joinByKeySql } from "./join-by-key.js";
import { actionsSinceSql, anyKeySql, committedSinceReadSql, decodeLaterActions, endsInstance, laterActionsValueSql, onlyCompletesTasks } from "./later-actions.js";
import { isReadSql, latestTimeSql, nowSql } from "./reading-clock.js";

/** The tables of the module whose list it is: the registrations, and what the last reading of each instance told for this list. */
export type ListTables = Readonly<{
  registrations: string;
  part: string;
  /** So many instances are counted of one cause. A number above it only says that there are more, and not how many. */
  countedInstances: number;
}>;

/** So many of them every list of a server counts. */
export const { countedInstances } = currentListSizes;

/** An open instance that the list lacks for a failure, with the row of its registration. */
export type FailedInstance = Readonly<{ cause: UnreadCause; sinceEpochMs: number; registration: PostgresqlRow }>;

export type ListFacts = Pick<AgeOfReadings, "askedAtMs" | "nowEpochMs"> & Readonly<{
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
export type ActedOn = Readonly<{
  ended: ReadonlySet<string>;
  causes: readonly Readonly<{ cause: typeof UnreadCause.NotReadYet | typeof UnreadCause.TaskCompleted; processInstances: number; sinceEpochMs: number }>[];
}>;

/** What one instance that owes a reading adds to `ActedOn`, by its stored key. */
type ActedInstances = ReadonlyMap<string, Readonly<{ isEnded: boolean; cause: ActedOn["causes"][number]["cause"]; freshAtEpochMs: number }>>;

/** What was done with all instances since they were read, and the numbers of the last actions that the statement could see. */
type SharedActedOn = Readonly<{ heads: readonly [work: unknown, operate: unknown]; instances: ActedInstances; told: ActedOn }>;

/** For how long after it ended one reading of what was done serves every look, and for how much longer while the next one runs or fails. */
export type ActedOnSharing = Readonly<{ sharedForMs: number; meanwhileForMs: number }>;

/**
 * While the looks at the engine's list stand still every open instance is old but for those that were read or confirmed one by one, and only going through
 * the readings tells which those are. So often that is done, and no look waits for it. It ends with the thousandth old one, but where nearly
 * all are confirmed it goes through all of them.
 */
const wholeEveryMs = 30_000;

/**
 * What a list tells beside its entries: how old it is, and which instances it lacks. Each number comes from an index that holds only the instances
 * that it is about, so nothing of it grows with the instances that are open and at rest.
 *
 * An instance that the engine's list shows as it was read is as new as the last look at that list. So while the look itself is young enough,
 * only the instances can be too old of which the list has shown another step since.
 */
export class PostgresqlListFacts {
  readonly #whole: HeldReading<WholeAge>;
  /** How many instances are open, which only a list with old ones says. */
  readonly #open: HeldReading<number>;
  readonly #acted: SharedReading<SharedActedOn> | null;

  /** Without `actedOnSharing` each look goes through all that is owed a reading. */
  constructor(private readonly options: ListTables & Readonly<{ runtime: Pick<PostgresqlRuntime, "query">; maxAgeMs: number; actedOnSharing?: ActedOnSharing | undefined; reportFailure: (error: unknown) => void }>) {
    const { runtime, maxAgeMs, registrations, actedOnSharing, reportFailure } = options;
    this.#acted = actedOnSharing === undefined ? null
      : new SharedReading(async () => await this.#readActedOn(), actedOnSharing.sharedForMs, undefined, actedOnSharing.meanwhileForMs);
    this.#whole = new HeldReading({
      read: async () => {
        const { rows: [row] } = await runtime.query({ text: wholeSql(options), values: [maxAgeMs] });
        return { aged: Number(row!.aged), nowEpochMs: Number(row!.now_epoch_ms), oldestFoundEpochMs: timeOrNull(row!.oldest_found_epoch_ms), oldestBehindEpochMs: timeOrNull(row!.oldest_behind_epoch_ms) };
      },
      heldForMs: wholeEveryMs, reportFailure,
    });
    this.#open = new HeldReading({
      read: async () => Number((await runtime.query({ text: `SELECT count(*) AS open_instances FROM ${registrations} AS process WHERE ${isOpen}` })).rows[0]!.open_instances),
      heldForMs: wholeEveryMs, reportFailure,
    });
  }

  /** `null` before a recovery Worker has read anything, when there is nothing to tell of any instance. */
  async read(): Promise<ListFacts | null> {
    const { runtime, maxAgeMs } = this.options;
    const askedAtMs = performance.now();
    const { rows: [state] } = await runtime.query({ text: stateSql(this.options) });
    if (state?.has_begun !== true) return null;
    const [nowEpochMs, silentSinceEpochMs] = [Number(state.now_epoch_ms), timeOrNull(state.silent_since_epoch_ms)];
    const [lookedAtEpochMs, lastReadEpochMs, firstReadEpochMs] = [timeOrNull(state.looked_at_epoch_ms), timeOrNull(state.last_read_at_epoch_ms), timeOrNull(state.first_read_at_epoch_ms)];
    const isOld = (epochMs: number): boolean => nowEpochMs - epochMs > maxAgeMs;
    // None of the instances at rest is older than this, which is what the view `fresh_readings` calculates for each of them.
    const atRestUntilEpochMs = earliest(latestOf(firstReadEpochMs, earliest(lookedAtEpochMs, timeOrNull(state.unshown_since_epoch_ms))), silentSinceEpochMs);

    let age: Readonly<{ aged: number; oldestEpochMs: number | null }> = { aged: 0, oldestEpochMs: null };
    if (firstReadEpochMs !== null && atRestUntilEpochMs !== null) {
      if (isOld(atRestUntilEpochMs)) {
        // Until all ages are read for the first time all instances are told as old, as they are but for those that were read one by one meanwhile.
        const whole = this.#whole.look();
        age = whole === null ? { aged: await this.#open.need(), oldestEpochMs: atRestUntilEpochMs } : { aged: whole.aged, oldestEpochMs: oldestOf(whole, atRestUntilEpochMs, this.options) };
      } else {
        const { rows: [behind] } = await runtime.query({ text: behindSql(this.options), values: [maxAgeMs] });
        age = { aged: Number(behind!.aged), oldestEpochMs: earliest(atRestUntilEpochMs, timeOrNull(behind!.oldest_epoch_ms)) };
      }
    }
    const lastReadingEpochMs = Math.min(nowEpochMs, silentSinceEpochMs ?? latestOf(lookedAtEpochMs, lastReadEpochMs, timeOrNull(state.listed_at_epoch_ms)) ?? nowEpochMs);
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

  /**
   * What was done with instances since they were read, nothing of it missing at the time of this look. To go through all that is owed a reading costs
   * the more the further the Workers are behind, so one reading of that serves every look for a moment, and each look asks only for what came after
   * the numbers that the reading saw. An instance that was read in that moment is told for so much longer, which says too much and never too little.
   */
  async actedOn(): Promise<ActedOn> {
    if (this.#acted === null) return (await this.#readActedOn()).told;
    const { value: { heads, instances, told }, isEarlier } = await this.#acted.look();
    if (!isEarlier) return told;
    const { rows } = await this.options.runtime.query({ text: actedOnSql(this.options, actedOnAfterSql(this.options)), values: heads });
    const later = actedInstances(rows);
    return later.size === 0 ? told : actedOnOf(new Map([...instances, ...later]));
  }

  /** Reads what the looks share of `actedOn` before anybody looks. What fails is told to the first look. */
  async prepare(): Promise<void> {
    await this.#acted?.look().catch(() => undefined);
  }

  async #readActedOn(): Promise<SharedActedOn> {
    const { rows } = await this.options.runtime.query({ text: sharedActedOnSql(this.options) });
    const instances = actedInstances(rows);
    return { heads: [rows[0]!.work_action_head, rows[0]!.operate_action_head], instances, told: actedOnOf(instances) };
  }

  /** Waits for what is being read beside the looks. */
  async settled(): Promise<void> {
    await Promise.all([this.#whole.settled(), this.#open.settled()]);
  }
}

function actedInstances(rows: readonly PostgresqlRow[]): ActedInstances {
  const instances = new Map<string, Readonly<{ isEnded: boolean; cause: ActedOn["causes"][number]["cause"]; freshAtEpochMs: number }>>();
  for (const row of rows) {
    const later = decodeLaterActions(row.later_actions);
    if (later.length === 0) continue;
    instances.set(Buffer.from(row.process_instance_id as Uint8Array).toString(), {
      isEnded: endsInstance(later), cause: onlyCompletesTasks(later) ? UnreadCause.TaskCompleted : UnreadCause.NotReadYet, freshAtEpochMs: Number(row.fresh_at_epoch_ms),
    });
  }
  return instances;
}

function actedOnOf(instances: ActedInstances): ActedOn {
  const causes = new Map<ActedOn["causes"][number]["cause"], ActedOn["causes"][number]>();
  for (const { cause, freshAtEpochMs } of instances.values()) {
    const { processInstances, sinceEpochMs } = causes.get(cause) ?? { processInstances: 0, sinceEpochMs: freshAtEpochMs };
    causes.set(cause, { cause, processInstances: processInstances + 1, sinceEpochMs: Math.min(sinceEpochMs, freshAtEpochMs) });
  }
  return { ended: new Set([...instances].flatMap(([key, { isEnded }]) => isEnded ? [key] : [])), causes: [...causes.values()] };
}

/** How many instances are too old, `countedInstances` and one more at the most, and the oldest of these and of all that are behind. */
type WholeAge = Readonly<{ aged: number; nowEpochMs: number; oldestFoundEpochMs: number | null; oldestBehindEpochMs: number | null }>;

/** Since when no instance has changed in the list, where the looks stand still. None at rest is older than `atRestUntilEpochMs`. */
function oldestOf({ aged, nowEpochMs, oldestFoundEpochMs, oldestBehindEpochMs }: WholeAge, atRestUntilEpochMs: number, { countedInstances: counted, maxAgeMs }: Readonly<{ countedInstances: number; maxAgeMs: number }>): number {
  if (aged > 0 && aged <= counted && oldestFoundEpochMs !== null) return oldestFoundEpochMs;
  const noneIsOlder = earliest(atRestUntilEpochMs, oldestBehindEpochMs) ?? atRestUntilEpochMs;
  return aged === 0 ? Math.max(noneIsOlder, nowEpochMs - maxAgeMs) : noneIsOlder;
}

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

/**
 * That the reading `reading` is not the last one of an instance that ended. Its row stays until a whole look finds the instance gone, which beside very many open
 * ones takes minutes, in which thousands end, and while the looks stand still it stays as long. No list has these instances, and in the order of time they
 * would stand in front of the others. Two indexes leave them out by the very words of this condition.
 */
const isNotEnded = "(reading.read_mark = 'missing' AND reading.incomplete_readings = 0) IS NOT TRUE";

/**
 * A range of `column` in the order of one of these two indexes, whose second column is the key. With a range for that as well, which leaves nothing out, PostgreSQL
 * expects hardly any row also where nothing was analyzed, and begins at the first one. With the first range alone it collected and sorted all that are in
 * it, however few of them are wanted (run 53302039815).
 */
const inOrderOf = (column: string, until: string): string =>
  `reading.${column} BETWEEN (SELECT 0::bigint) AND (SELECT ${until}) AND ${anyKeySql("reading.process_instance_id")} AND ${isNotEnded}`;

const stateSql = (tables: ListTables): string => `
  SELECT ${nowSql} AS now_epoch_ms,
    EXISTS (SELECT 1 FROM ${look} WHERE began_at_epoch_ms IS NOT NULL) OR EXISTS (SELECT 1 FROM ${readings} WHERE read_at_epoch_ms IS NOT NULL) AS has_begun,
    (SELECT began_at_epoch_ms FROM ${look} WHERE began_at_epoch_ms <= ${latest}) AS looked_at_epoch_ms,
    (SELECT unshown_since_epoch_ms FROM ${look}) AS unshown_since_epoch_ms,
    (SELECT listed_at_epoch_ms FROM ${look} WHERE listed_at_epoch_ms <= ${latest}) AS listed_at_epoch_ms,
    (SELECT since_epoch_ms FROM bpmn_platform.engine_silence) AS silent_since_epoch_ms,
    (SELECT max(read_at_epoch_ms) FROM ${readings} WHERE read_at_epoch_ms <= ${latest}) AS last_read_at_epoch_ms,
    (SELECT reading.read_at_epoch_ms FROM ${readings} AS reading WHERE ${inOrderOf("read_at_epoch_ms", latest)} AND ${isListed(tables)} ORDER BY reading.read_at_epoch_ms LIMIT 1) AS first_read_at_epoch_ms
`;

/**
 * Since when the instances are behind of which the engine's list has shown another step than was read, the first `atMost` of them up to the time `until`.
 * `isReadSql` keeps PostgreSQL from taking the index of the times of the readings beside the one of these times, and with that all of them.
 */
const behindFirstSql = (tables: ListTables, until: string, atMost: number): string => `
  SELECT reading.behind_since_epoch_ms FROM ${readings} AS reading
  WHERE ${inOrderOf("behind_since_epoch_ms", until)}
    AND ${isReadSql("reading")} AND ${isListed(tables)}
  ORDER BY reading.behind_since_epoch_ms LIMIT ${String(atMost)}
`;
const oldestBehindSql = (tables: ListTables): string => `(${behindFirstSql(tables, `${String(Number.MAX_SAFE_INTEGER)}::bigint`, 1)})`;

/** How many of them are older than `$1`, `countedInstances` and one more at the most, and how old the oldest is. */
const behindSql = (tables: ListTables): string => `
  SELECT (SELECT count(*) FROM (${behindFirstSql(tables, `${nowSql} - $1::bigint - 1`, tables.countedInstances + 1)}) AS behind) AS aged,
    ${oldestBehindSql(tables)} AS oldest_epoch_ms
`;

/** The same of all instances that the list has. Those that were read longest ago come first, as they are the likeliest to be old. */
const wholeSql = (tables: ListTables): string => `
  SELECT count(*) AS aged, min(old.fresh_at_epoch_ms) AS oldest_found_epoch_ms, ${nowSql} AS now_epoch_ms, ${oldestBehindSql(tables)} AS oldest_behind_epoch_ms
  FROM (
    SELECT fresh.fresh_at_epoch_ms FROM ${readings} AS reading
    ${joinByKeySql("bpmn_platform.fresh_readings", "fresh", "fresh.process_instance_id = reading.process_instance_id")}
    WHERE ${inOrderOf("read_at_epoch_ms", latest)} AND fresh.fresh_at_epoch_ms < ${nowSql} - $1::bigint AND ${isListed(tables)}
    ORDER BY reading.read_at_epoch_ms LIMIT ${String(tables.countedInstances + 1)}
  ) AS old
`;

/**
 * The open instances that the list lacks, by why. A reading of a time to come counts as none (`isReadSql`). Each cause has at most
 * `countedInstances` and one more, and the failures come with their registrations, of which the list names some.
 */
const lackedSql = ({ registrations, part, countedInstances: most }: ListTables): string => {
  const counted = String(most + 1);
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
      SELECT process.process_instance_id FROM ${registrations} AS process WHERE NOT process.has_part AND ${isOpen} AND ${anyKeySql("process.process_instance_id")} LIMIT ${String(2 * most + 2)}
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

/** What was done since its reading with each of the instances that the SELECT `owed` names as `candidate_key`. */
const actedOnSql = (tables: ListTables, owed: string): string => `
  SELECT owed.candidate_key AS process_instance_id, ${laterActionsValueSql("reading")} AS later_actions, fresh.fresh_at_epoch_ms
  FROM (${owed}) AS owed
  ${joinByKeySql(readings, "reading", "reading.process_instance_id = owed.candidate_key")}
  ${joinByKeySql("bpmn_platform.fresh_readings", "fresh", "fresh.process_instance_id = owed.candidate_key")}
  WHERE fresh.fresh_at_epoch_ms IS NOT NULL AND ${isListed(tables)}
`;

/** The same of all instances, with the numbers that this statement saw, also where nothing was done with any. */
const sharedActedOnSql = (tables: ListTables): string => `
  SELECT heads.work_action_head, heads.operate_action_head, acted.process_instance_id, acted.later_actions, acted.fresh_at_epoch_ms
  FROM bpmn_platform.instance_action_heads AS heads LEFT JOIN (${actedOnSql(tables, committedSinceReadSql(tables.countedInstances + 1))} OFFSET 0) AS acted ON true
`;

/** The instances with which something was done after the numbers `$1` and `$2`. */
const actedOnAfterSql = ({ countedInstances: most }: ListTables): string => `
  SELECT DISTINCT later.process_instance_id AS candidate_key FROM (${actionsSinceSql({ work: "$1", operate: "$2" })}) AS later LIMIT ${String(most + 1)}
`;
