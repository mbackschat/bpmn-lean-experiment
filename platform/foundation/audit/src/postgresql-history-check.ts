import { DiagnosedFailure, FailureDiagnosis, HistoryMarkKind } from "@bpmn-lean/platform-contracts";
import type { ActionHistoryIndexLoss } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { copyOfRow, judgedEntry, maximumDifferingEntries, namesItsProcess, readableCopy } from "./history-entry.js";
import { workStream } from "./postgresql-audit-repository.js";
import { readHeads, sourceColumnsSql, sourceCopy } from "./postgresql-audit-stream.js";
import type { PostgresqlAuditStream, PostgresqlAuditTables, SourceRow } from "./postgresql-audit-stream.js";
import { boundSql, decodeAuditInteger, rowsByOrdinal } from "./postgresql-audit-values.js";
import { countedFurther, noIndexCounted } from "./postgresql-history-indexes.js";
import type { FoundByCounting, IndexCounting } from "./postgresql-history-indexes.js";
import { checkEveryMs, checksTable, damageTable, HistoryName, isLateSql, KnownDamage, nowSql, unmarkedSql } from "./postgresql-history-damage.js";
import { deletedAmong, undeletedNumbers } from "./postgresql-history-marks.js";
import { isUnreadableRecord, readableParts, upToRefusals } from "./postgresql-history-parts.js";
import { incidentStream } from "./postgresql-incident-audit-repository.js";

/** How many entries are read and judged at once. Nothing else of the recovery Worker runs while they are judged. */
const portionLength = 1_000;
/** How many entries that were all deleted one statement passes over at most, by a row of marks for each thousand. */
const skippedAtOnce = 10_000_000;
/** How many refusals it takes at most to narrow down what of a portion the database cannot read in one record. One damaged page of a table takes about 50. */
const narrowingRefusals = 500;

/** Selects the key of each history whose check is due or not at its end, as `candidate_key`. One that began in a time to come is from before the clock was put back. */
export const dueActionHistoryChecksSql = `
  SELECT convert_to(history.name, 'UTF8') AS candidate_key
  FROM (VALUES ('${HistoryName.Incident}'), ('${HistoryName.Work}')) AS history (name)
  LEFT JOIN ${checksTable} AS stored ON stored.history = history.name
  WHERE stored.history IS NULL OR stored.through_ordinal IS NOT NULL
    OR stored.began_at_epoch_ms <= ${nowSql} - ${String(checkEveryMs)} OR stored.began_at_epoch_ms > ${nowSql}
`;

/**
 * `isCompared` is false where a head is lost or cannot be read, or an entry stands behind one, so that nobody knows how far the history goes.
 * The numbers are then only what was found until that showed. What the database cannot read counts as damaged.
 */
type Result = Readonly<{ entries: number; damaged: number; missing: number; isCompared: boolean; indexLosses: readonly ActionHistoryIndexLoss[]; uncountedTables: readonly string[] }>;

/** What the last checks of both histories found together, and how many of these entries it did not name; `checkedAtEpochMs` is the time of the older one, and `isLate` says that a day went by without one. */
export type ActionHistoryCheckResult = Result & Readonly<{ unmarked: number; checkedAtEpochMs: number; isLate: boolean }>;

/** Where a check stands. Entries are never changed, and a deleted one leaves its mark, so one that goes on later tells of the same history. */
type Progress = Readonly<{ beganAtEpochMs: number; through: number; checked: number; damaged: number; missing: number; counting: IndexCounting }>;

type NotWhole = Readonly<{ ordinal: number; kind: KnownDamage }>;

/** What one attempt found of the entries behind `after`: those to name that are damaged or missing, up to `through` or, where that is null, of all. */
type Found = Readonly<{ named: readonly NotWhole[]; after: number; through: number | null }>;

type CheckContext = Readonly<{ deadlineEpochMs: number; signal: AbortSignal }>;

/**
 * Compares every entry of a history in both records once a day, whether or not anybody looks at it. A look compares the newest entries and those
 * that it shows, and takes from here which others are damaged. Among the newest it decodes only what it shows, so it does not see an entry that
 * both records hold alike and damaged, or a column of the second record by which it did not select. Nor does it read the process that the first
 * record names beside an event, by which the lists find the instance to read again. An index that lost entries hides them from each look that asks
 * it, so the check counts through those too.
 *
 * An entry that was deleted with its ended instance is no loss. The marks are asked after both records, or one that was deleted meanwhile would be one.
 */
export class ActionHistoryCheck {
  constructor(private readonly database: Pick<PostgresqlRuntime, "query" | "transaction">) {}

  /**
   * Takes the check of one history further, for at most half of the time that is left, and returns what to store of it. It goes on behind any
   * damage, since what lies behind is otherwise never compared, and names the first `maximumDifferingEntries` and counts the others. `damage` is for
   * the log, at each end of a check that found some, so that it comes again every day.
   */
  async step(itemKey: Uint8Array, context: CheckContext): Promise<Readonly<{ apply: (session: PostgresqlSession) => Promise<void>; damage: DiagnosedFailure | null }>> {
    const history = Buffer.from(itemKey).toString("utf8");
    switch (history) {
      case HistoryName.Work:
        return await this.#step(history, workStream, context);
      case HistoryName.Incident:
        return await this.#step(history, incidentStream, context);
      default:
        throw new TypeError("the key names no action history");
    }
  }

  async #step<Event extends Readonly<{ hostingProcessInstanceId: string }>, Row extends PostgresqlRow>(
    history: HistoryName, stream: PostgresqlAuditStream<Event, Row>, { deadlineEpochMs, signal }: CheckContext,
  ) {
    const startedAtMs = Date.now();
    const [endsAtMs, narrowsUntilMs] = [2, 4 / 3].map((part) => startedAtMs + (deadlineEpochMs - startedAtMs) / part) as [number, number];
    const { nowEpochMs, running } = await this.#stored(history);
    let progress = running ?? { beganAtEpochMs: nowEpochMs, through: 0, checked: 0, damaged: 0, missing: 0, counting: noIndexCounted };
    const after = progress.checked;
    const named: NotWhole[] = [];
    const ended = (isCompared: boolean, { losses: indexLosses, uncountedTables }: FoundByCounting) => {
      const { through: entries, damaged, missing } = progress;
      const isWhole = isCompared && damaged + missing + indexLosses.length + uncountedTables.length === 0;
      return {
        apply: async (session: PostgresqlSession) => { await store(session, history, progress, { named, after, through: isCompared ? null : progress.checked }, { nowEpochMs, entries, damaged, missing, isCompared, indexLosses, uncountedTables }); },
        damage: isWhole ? null : new DiagnosedFailure(FailureDiagnosis.ActionHistoryDamaged),
      };
    };
    const heads = await this.#heads(stream);
    const paused = () => ({ apply: async (session: PostgresqlSession) => { await store(session, history, progress, { named, after, through: progress.checked }, null); }, damage: null });
    const isOver = () => Date.now() >= endsAtMs || signal.aborted;
    if (heads === null) return ended(false, { losses: [], uncountedTables: [] });
    // As far as the copies go: a look judges each entry behind that by itself, and one that the first record lost with its head belongs here.
    if (running === null) progress = { ...progress, through: heads.sink };
    while (progress.checked < progress.through) {
      const last = Math.min(progress.checked + portionLength, progress.through);
      const nameable = Math.max(0, maximumDifferingEntries - progress.damaged - progress.missing);
      const { notWhole, isDeleted } = await this.#portion(stream, progress.checked + 1, last, nameable === 0 ? 0 : narrowsUntilMs);
      const missing = notWhole.filter(({ kind }) => kind === KnownDamage.Missing).length;
      progress = { ...progress, checked: last, damaged: progress.damaged + notWhole.length - missing, missing: progress.missing + missing };
      named.push(...notWhole.slice(0, nameable));
      if (isDeleted && progress.checked < progress.through) progress = { ...progress, checked: await this.#deletedUpTo(history, progress.checked, progress.through) };
      if (progress.checked < progress.through && isOver()) return paused();
    }
    const { counting, found } = await countedFurther(this.database, history, progress.through, progress.counting, isOver);
    progress = { ...progress, counting };
    return found === null ? paused() : ended(true, found);
  }

  async #heads(stream: PostgresqlAuditTables): ReturnType<typeof readHeads> {
    try {
      return await readHeads(this.database, stream);
    } catch (error: unknown) {
      if (!isUnreadableRecord(error)) throw error;
      return null;
    }
  }

  async #stored(history: string): Promise<Readonly<{ nowEpochMs: number; running: Progress | null }>> {
    const { rows: [row] } = await this.database.query<PostgresqlRow>({
      text: `SELECT ${nowSql} AS now_epoch_ms, stored.* FROM (SELECT $1::text AS name) AS history LEFT JOIN ${checksTable} AS stored ON stored.history = history.name`,
      values: [history],
    });
    const nowEpochMs = decodeAuditInteger(row?.now_epoch_ms, "time of the database");
    if ((row?.through_ordinal ?? null) === null) return { nowEpochMs, running: null };
    const [beganAtEpochMs, through, checked, damaged, missing] = [row!.began_at_epoch_ms, row!.through_ordinal, row!.checked_ordinal, row!.found_damaged, row!.found_missing]
      .map((value) => decodeAuditInteger(value, "stored check")) as [number, number, number, number, number];
    return { nowEpochMs, running: { beganAtEpochMs, through, checked, damaged, missing, counting: row!.counting as IndexCounting } };
  }

  /** The number up to which all entries behind `checked` were deleted, as far as one statement looks. A history can have many more deleted entries than others. */
  async #deletedUpTo(history: HistoryName, checked: number, through: number): Promise<number> {
    const last = Math.min(through, checked + skippedAtOnce);
    const [next] = await undeletedNumbers(this.database, history, { first: checked + 1, last, isDescending: false, limit: 1 });
    return next === undefined ? last : checked + Math.floor((next - checked - 1) / portionLength) * portionLength;
  }

  /** The entries from `first` to `last` that are not whole in both records, in their order, and whether all of them were deleted. */
  async #portion<Event extends Readonly<{ hostingProcessInstanceId: string }>, Row extends PostgresqlRow>(
    stream: PostgresqlAuditStream<Event, Row>, first: number, last: number, narrowsUntilMs: number,
  ): Promise<Readonly<{ notWhole: readonly NotWhole[]; isDeleted: boolean }>> {
    const refused = new Set<number>();
    const read = async <Read extends PostgresqlRow>(columnsSql: string, table: string): Promise<ReadonlyMap<number, Read | null>> => {
      // Each record has its own, so that damage to the first one leaves enough for the second.
      const isWithinLimit = upToRefusals(narrowingRefusals, () => undefined);
      const mayNarrow = () => isWithinLimit() && Date.now() < narrowsUntilMs;
      const rows: Read[] = [];
      for await (const part of readableParts(first, last, { mayNarrow }, async (from, to) => (await this.database.query<Read>({
        text: `SELECT ordinal::text AS ordinal, ${columnsSql} FROM ${table} WHERE ordinal BETWEEN ${boundSql("$1")} AND ${boundSql("$2")}`, values: [from, to],
      })).rows)) {
        if (part.isRead) rows.push(...part.found);
        else for (let ordinal = part.from; ordinal <= part.to; ordinal += 1) refused.add(ordinal);
      }
      return rowsByOrdinal(rows, `ordinal of the ${stream.name}`);
    };
    const sources = await read<SourceRow & Readonly<{ hosting_process_instance_id: unknown }>>(`${sourceColumnsSql}, hosting_process_instance_id`, stream.source);
    const sinks = await read<Row>(stream.columnsSql, stream.sink);
    const lacking = Array.from({ length: last - first + 1 }, (_, index) => first + index).filter((ordinal) => !refused.has(ordinal) && !(sources.has(ordinal) && sinks.has(ordinal)));
    const deleted = await deletedAmong(this.database, stream.history, lacking, [stream.source, stream.sink]);
    const notWhole: NotWhole[] = [];
    for (let ordinal = first; ordinal <= last; ordinal += 1) {
      if (deleted.has(ordinal)) continue;
      const isUnreadable = refused.has(ordinal);
      const source = sources.get(ordinal);
      const entry = judgedEntry(ordinal, copyOfRow(source, (row) => sourceCopy(stream, row)), copyOfRow(sinks.get(ordinal), (row) => readableCopy(() => stream.decodeRow(row).event)));
      if (isUnreadable || entry.kind !== "whole" || !namesItsProcess(source?.hosting_process_instance_id, entry.event)) {
        notWhole.push({ ordinal, kind: !isUnreadable && entry.kind === HistoryMarkKind.Missing ? KnownDamage.Missing : KnownDamage.Damaged });
      }
    }
    return { notWhole, isDeleted: deleted.size === last - first + 1 };
  }
}

/** `result` ends the check, and null leaves the last one in its place. What is known of entries that this attempt did not read stays as it is. */
async function store(session: PostgresqlSession, history: string, progress: Progress, found: Found, result: Result & Readonly<{ nowEpochMs: number }> | null): Promise<void> {
  const running = result === null ? [progress.through, progress.checked, progress.damaged, progress.missing, JSON.stringify(progress.counting)] : [null, null, null, null, null];
  const ended = result === null ? [null, null, null, null, null, null, null, null]
    : [result.nowEpochMs, result.entries, result.damaged, result.missing, result.isCompared, progress.beganAtEpochMs, JSON.stringify(result.indexLosses), JSON.stringify(result.uncountedTables)];
  const kept = result === null ? "" : `, result_at_epoch_ms = EXCLUDED.result_at_epoch_ms, result_entries = EXCLUDED.result_entries, result_damaged = EXCLUDED.result_damaged,
      result_missing = EXCLUDED.result_missing, result_compared = EXCLUDED.result_compared, result_began_at_epoch_ms = EXCLUDED.result_began_at_epoch_ms,
      result_index_losses = EXCLUDED.result_index_losses, result_uncounted_tables = EXCLUDED.result_uncounted_tables`;
  await session.query({
    text: `
      INSERT INTO ${checksTable} (history, began_at_epoch_ms, through_ordinal, checked_ordinal, found_damaged, found_missing, counting,
        result_at_epoch_ms, result_entries, result_damaged, result_missing, result_compared, result_began_at_epoch_ms, result_index_losses, result_uncounted_tables)
      VALUES ($1, $2, $3, $4, $5, $6, $7::jsonb, $8, $9, $10, $11, $12, $13, $14::jsonb, $15::jsonb)
      ON CONFLICT (history) DO UPDATE SET began_at_epoch_ms = EXCLUDED.began_at_epoch_ms, through_ordinal = EXCLUDED.through_ordinal, checked_ordinal = EXCLUDED.checked_ordinal,
        found_damaged = EXCLUDED.found_damaged, found_missing = EXCLUDED.found_missing, counting = EXCLUDED.counting${kept}`,
    values: [history, progress.beganAtEpochMs, ...running, ...ended],
  });
  await session.query({
    text: `DELETE FROM ${damageTable} WHERE history = $1 AND ordinal > $2::bigint AND ($3::bigint IS NULL OR ordinal <= $3::bigint)`, values: [history, found.after, found.through],
  });
  if (found.named.length > 0) await session.query({
    text: `INSERT INTO ${damageTable} (history, ordinal, kind) SELECT $1::text, named.* FROM unnest($2::bigint[], $3::text[]) AS named`,
    values: [history, found.named.map(({ ordinal }) => ordinal), found.named.map(({ kind }) => kind)],
  });
}

/** What both last checks found, and that they are late. Before both histories were checked once there is only the latter. Nothing is late for a history without entries: nobody misses a check of it. */
export async function readActionHistoryCheck(session: Pick<PostgresqlSession, "query">): Promise<ActionHistoryCheckResult | Readonly<{ checkedAtEpochMs: null; isLate: boolean }>> {
  const { rows: [row] } = await session.query<PostgresqlRow>({ text: `
    SELECT count(result_at_epoch_ms)::text AS histories, min(result_at_epoch_ms)::text AS checked_at, bool_or(history.has_entries AND ${isLateSql}) AS is_late,
      sum(result_entries)::text AS entries, sum(result_damaged)::text AS damaged, sum(result_missing)::text AS missing,
      bool_and(result_compared) AS is_compared, sum(${unmarkedSql})::text AS unmarked,
      (SELECT COALESCE(jsonb_agg(loss.value ORDER BY loss.value ->> 'index'), '[]') FROM ${checksTable} AS of_history CROSS JOIN LATERAL jsonb_array_elements(of_history.result_index_losses) AS loss) AS index_losses,
      (SELECT COALESCE(jsonb_agg(uncounted.name ORDER BY uncounted.name), '[]') FROM ${checksTable} AS of_history CROSS JOIN LATERAL jsonb_array_elements_text(of_history.result_uncounted_tables) AS uncounted (name)) AS uncounted_tables
    FROM (VALUES ${hasEntriesSql(HistoryName.Work, workStream)}, ${hasEntriesSql(HistoryName.Incident, incidentStream)}) AS history (name, has_entries)
    LEFT JOIN ${checksTable} AS stored ON stored.history = history.name
  ` });
  const isLate = row?.is_late === true;
  if (row === undefined || Number(row.histories) < Object.keys(HistoryName).length) return { checkedAtEpochMs: null, isLate };
  const [checkedAtEpochMs, entries, damaged, missing, unmarked] = [row.checked_at, row.entries, row.damaged, row.missing, row.unmarked]
    .map((value) => decodeAuditInteger(value, "stored check")) as [number, number, number, number, number];
  return { checkedAtEpochMs, isLate, entries, damaged, missing, unmarked, isCompared: row.is_compared === true, indexLosses: row.index_losses as readonly ActionHistoryIndexLoss[], uncountedTables: row.uncounted_tables as readonly string[] };
}

/** The history with whether it has entries, as a row of VALUES. A head that is lost says nothing of its entries, so they count as there. */
function hasEntriesSql(history: HistoryName, { sourceHead, sinkHead }: PostgresqlAuditTables): string {
  const isBegun = (head: string) => `COALESCE((SELECT max(head) FROM ${head}), 1) > 0`;
  return `('${history}', ${isBegun(sourceHead)} OR ${isBegun(sinkHead)})`;
}
