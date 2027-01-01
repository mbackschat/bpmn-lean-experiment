import { DiagnosedFailure, FailureDiagnosis, HistoryMarkKind } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { judgedEntry, maximumDifferingEntries, namesItsProcess, readableCopy } from "./history-entry.js";
import { isUnreadableRecord } from "./postgresql-audit-record.js";
import { workStream } from "./postgresql-audit-repository.js";
import { sourceColumnsSql, sourceCopy } from "./postgresql-audit-stream.js";
import type { PostgresqlAuditStream, PostgresqlAuditTables, SourceRow } from "./postgresql-audit-stream.js";
import { decodeAuditInteger, requireAuditOrdinal } from "./postgresql-audit-values.js";
import { incidentStream } from "./postgresql-incident-audit-repository.js";

const checksTable = "bpmn_platform.action_history_checks";
/** Which entries the checks found damaged or missing. */
const damageTable = "bpmn_platform.action_history_damage";
const nowSql = "floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint";

/** A check begins this long after the one before began. */
const checkEveryMs = 86_400_000;

/** How many entries are read and judged at once. Nothing else of the recovery Worker runs while they are judged. */
const portionLength = 1_000;

/** The two action histories, by what their actions are about: tasks, or steps and instances. */
const HistoryName = { Work: "work", Incident: "incident" } as const;

/** Selects the key of each history whose check is due or not at its end, as `candidate_key`. One that began in a time to come is from before the clock was put back. */
export const dueActionHistoryChecksSql = `
  SELECT convert_to(history.name, 'UTF8') AS candidate_key
  FROM (VALUES ('${HistoryName.Incident}'), ('${HistoryName.Work}')) AS history (name)
  LEFT JOIN ${checksTable} AS stored ON stored.history = history.name
  WHERE stored.history IS NULL OR stored.through_ordinal IS NOT NULL
    OR stored.began_at_epoch_ms <= ${nowSql} - ${String(checkEveryMs)} OR stored.began_at_epoch_ms > ${nowSql}
`;

/** `isCompared` is false where the two records could not be compared entry by entry. The numbers are then only what was found until that showed. */
type Result = Readonly<{ entries: number; damaged: number; missing: number; isCompared: boolean }>;

/** What the last checks of both histories found together; `checkedAtEpochMs` is the time of the older one, and `isLate` says that a day went by without one. */
export type ActionHistoryCheckResult = Result & Readonly<{ checkedAtEpochMs: number; isLate: boolean }>;

/** Where a check stands. Entries are never changed or removed, so one that goes on later tells of the same history. */
type Progress = Readonly<{ beganAtEpochMs: number; through: number; checked: number; damaged: number; missing: number }>;

/** What one attempt found of the entries behind `after`: the numbers of those that are damaged or missing, up to `through` or, where that is null, of all. */
type Found = Readonly<{ ordinals: readonly number[]; after: number; through: number | null }>;

type CheckContext = Readonly<{ deadlineEpochMs: number; signal: AbortSignal }>;

/**
 * Compares every entry of a history in both records once a day, whether or not anybody looks at it. A look compares everything too, but it
 * decodes only what it shows, so it does not see an entry that both records hold alike and damaged, or a column of the second record by which it did
 * not select. Nor does it read the process that the first record names beside an event, by which the lists find the instance to read again.
 */
export class ActionHistoryCheck {
  constructor(private readonly database: Pick<PostgresqlRuntime, "query">) {}

  /**
   * Takes the check of one history further, for at most half of the time that is left, and returns what to store of it. `damage` is for the log, at each
   * end of a check that found some, so that it comes again every day.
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
    history: string, stream: PostgresqlAuditStream<Event, Row>, { deadlineEpochMs, signal }: CheckContext,
  ) {
    const startedAtMs = Date.now();
    const endsAtMs = startedAtMs + (deadlineEpochMs - startedAtMs) / 2;
    const { nowEpochMs, running } = await this.#stored(history);
    let progress = running ?? { beganAtEpochMs: nowEpochMs, through: 0, checked: 0, damaged: 0, missing: 0 };
    const after = progress.checked;
    const ordinals: number[] = [];
    const ended = (isCompared: boolean) => {
      const { through: entries, damaged, missing } = progress;
      const isWhole = isCompared && damaged + missing === 0;
      return {
        apply: async (session: PostgresqlSession) => { await store(session, history, progress, { ordinals, after, through: isCompared ? null : progress.checked }, { nowEpochMs, entries, damaged, missing, isCompared }); },
        damage: isWhole ? null : new DiagnosedFailure(FailureDiagnosis.ActionHistoryDamaged),
      };
    };
    try {
      const heads = await this.#heads(stream);
      if (heads === null) return ended(false);
      if (running === null) progress = { ...progress, through: Math.max(heads.source, heads.sink) };
      while (progress.checked < progress.through) {
        const last = Math.min(progress.checked + portionLength, progress.through);
        const { damaged, missing } = await this.#portion(stream, progress.checked + 1, last, heads.sink);
        progress = { ...progress, checked: last, damaged: progress.damaged + damaged.length, missing: progress.missing + missing.length };
        ordinals.push(...damaged, ...missing);
        if (progress.damaged + progress.missing > maximumDifferingEntries) return ended(false);
        if (progress.checked < progress.through && (Date.now() >= endsAtMs || signal.aborted)) {
          return { apply: async (session: PostgresqlSession) => { await store(session, history, progress, { ordinals, after, through: progress.checked }, null); }, damage: null };
        }
      }
      return ended(true);
    } catch (error: unknown) {
      if (!isUnreadableRecord(error)) throw error;
      return ended(false);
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
    return { nowEpochMs, running: { beganAtEpochMs, through, checked, damaged, missing } };
  }

  /** Null where a record has no head of use, or holds an entry behind its head. An entry and the head that counts it are stored in one transaction. The last entry is read from the end of the key, however many there are. */
  async #heads({ source, sourceHead, sink, sinkHead }: PostgresqlAuditTables): Promise<Readonly<{ source: number; sink: number }> | null> {
    const { rows: [row] } = await this.database.query<PostgresqlRow>({ text: `
      SELECT source_head.head::text AS source_head, sink_head.head::text AS sink_head,
        COALESCE((SELECT max(ordinal) FROM ${source}) > source_head.head, false) OR COALESCE((SELECT max(ordinal) FROM ${sink}) > sink_head.head, false) AS exceeds
      FROM ${sourceHead} AS source_head CROSS JOIN ${sinkHead} AS sink_head
      WHERE source_head.singleton = true AND sink_head.singleton = true
    ` });
    return row === undefined || row.exceeds !== false ? null
      : { source: decodeAuditInteger(row.source_head, "source head"), sink: decodeAuditInteger(row.sink_head, "sink head") };
  }

  /** The entries that are damaged and missing among those from `from` to `to`, of which those up to `copied` were in both records before they are read. */
  async #portion<Event extends Readonly<{ hostingProcessInstanceId: string }>, Row extends PostgresqlRow>(
    stream: PostgresqlAuditStream<Event, Row>, from: number, to: number, copied: number,
  ): Promise<Readonly<{ damaged: readonly number[]; missing: readonly number[] }>> {
    const read = async <Read extends PostgresqlRow>(columnsSql: string, table: string): Promise<ReadonlyMap<number, Read>> => {
      const { rows } = await this.database.query<Read>({
        text: `SELECT ordinal::text AS ordinal, ${columnsSql} FROM ${table} WHERE ordinal BETWEEN $1::bigint AND $2::bigint`, values: [from, to],
      });
      return new Map(rows.map((row) => [requireAuditOrdinal(row.ordinal, `ordinal of the ${stream.name}`), row]));
    };
    const sources = await read<SourceRow & Readonly<{ hosting_process_instance_id: unknown }>>(`${sourceColumnsSql}, hosting_process_instance_id`, stream.source);
    const sinks = await read<Row>(stream.columnsSql, stream.sink);
    const [damaged, missing]: readonly [number[], number[]] = [[], []];
    for (let ordinal = from; ordinal <= to; ordinal += 1) {
      const [first, second] = [sources.get(ordinal), sinks.get(ordinal)];
      const entry = judgedEntry(ordinal, first === undefined ? undefined : sourceCopy(stream, first), second === undefined ? undefined : readableCopy(() => stream.decodeRow(second).event));
      const isNotCopied = entry.kind === HistoryMarkKind.OneRecord && second === undefined && ordinal > copied;
      if (entry.kind === HistoryMarkKind.Missing) missing.push(ordinal);
      else if (entry.kind !== "whole" && !isNotCopied) damaged.push(ordinal);
      else if (!namesItsProcess(first?.hosting_process_instance_id, entry.event)) damaged.push(ordinal);
    }
    return { damaged, missing };
  }
}

/** `result` ends the check, and null leaves the last one in its place. What is known of entries that this attempt did not read stays as it is. */
async function store(session: PostgresqlSession, history: string, progress: Progress, found: Found, result: Result & Readonly<{ nowEpochMs: number }> | null): Promise<void> {
  const running = result === null ? [progress.through, progress.checked, progress.damaged, progress.missing] : [null, null, null, null];
  const ended = result === null ? [null, null, null, null, null, null] : [result.nowEpochMs, result.entries, result.damaged, result.missing, result.isCompared, progress.beganAtEpochMs];
  const kept = result === null ? "" : `, result_at_epoch_ms = EXCLUDED.result_at_epoch_ms, result_entries = EXCLUDED.result_entries, result_damaged = EXCLUDED.result_damaged,
      result_missing = EXCLUDED.result_missing, result_compared = EXCLUDED.result_compared, result_began_at_epoch_ms = EXCLUDED.result_began_at_epoch_ms`;
  await session.query({
    text: `
      INSERT INTO ${checksTable} (history, began_at_epoch_ms, through_ordinal, checked_ordinal, found_damaged, found_missing,
        result_at_epoch_ms, result_entries, result_damaged, result_missing, result_compared, result_began_at_epoch_ms)
      VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, $12)
      ON CONFLICT (history) DO UPDATE SET began_at_epoch_ms = EXCLUDED.began_at_epoch_ms, through_ordinal = EXCLUDED.through_ordinal, checked_ordinal = EXCLUDED.checked_ordinal,
        found_damaged = EXCLUDED.found_damaged, found_missing = EXCLUDED.found_missing${kept}`,
    values: [history, progress.beganAtEpochMs, ...running, ...ended],
  });
  await session.query({
    text: `DELETE FROM ${damageTable} WHERE history = $1 AND ordinal > $2::bigint AND ($3::bigint IS NULL OR ordinal <= $3::bigint)`, values: [history, found.after, found.through],
  });
  if (found.ordinals.length > 0) await session.query({ text: `INSERT INTO ${damageTable} (history, ordinal) SELECT $1::text, unnest($2::bigint[])`, values: [history, found.ordinals] });
}

/** Null before both histories were checked once. */
export async function readActionHistoryCheck(session: Pick<PostgresqlSession, "query">): Promise<ActionHistoryCheckResult | null> {
  const { rows: [row] } = await session.query<PostgresqlRow>({ text: `
    SELECT count(*)::text AS histories, min(result_at_epoch_ms)::text AS checked_at, min(result_at_epoch_ms) < ${nowSql} - ${String(2 * checkEveryMs)} AS is_late,
       sum(result_entries)::text AS entries, sum(result_damaged)::text AS damaged,
      sum(result_missing)::text AS missing, bool_and(result_compared) AS is_compared
    FROM ${checksTable} WHERE result_at_epoch_ms IS NOT NULL
  ` });
  if (row === undefined || Number(row.histories) < Object.keys(HistoryName).length) return null;
  const [checkedAtEpochMs, entries, damaged, missing] = [row.checked_at, row.entries, row.damaged, row.missing].map((value) => decodeAuditInteger(value, "stored check")) as [number, number, number, number];
  return { checkedAtEpochMs, isLate: row.is_late === true, entries, damaged, missing, isCompared: row.is_compared === true };
}
