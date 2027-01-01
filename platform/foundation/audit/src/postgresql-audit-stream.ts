import { createHash } from "node:crypto";
import { setTimeout as pause } from "node:timers/promises";

import { DiagnosedFailure, FailureDiagnosis, HistoryComparison, HistoryMarkKind } from "@bpmn-lean/platform-contracts";
import type { HistoryCompleteness } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { historyDisagrees } from "./audit-contracts.js";
import { auditPageSql, contradictsFiltersSql, contradictsHostingSql, selectsByFiltersSql } from "./audit-filter.js";
import { damageOf, judgedEntry, readableCopy, mergedEntries, selectedEntry } from "./history-entry.js";
import type { HistoryCopy, HistoryDamageReport, HistoryEntry, HistoryReading, HistorySelection, HostedEvent } from "./history-entry.js";
import { differingOrdinals } from "./postgresql-audit-differences.js";
import { isPrefix, isUnreadableRecord, PostgresqlAuditRecord } from "./postgresql-audit-record.js";
import type { RecordReading } from "./postgresql-audit-record.js";
import { decodeAuditInteger, equalAuditBytes, numberedParameters, requireAuditOrdinal } from "./postgresql-audit-values.js";

/** One stream: where its producer stores the events, where they are delivered to, and how its reads fail. */
export type PostgresqlAuditTables = Readonly<{
  name: string;
  source: string;
  sourceHead: string;
  sink: string;
  sinkHead: string;
  /** The sink's column for what the source calls `action_outcome`. */
  outcomeColumn: "action_outcome" | "outcome";
  /** What a read returns of an event beside its ordinal. */
  columnsSql: string;
  unavailable: (cause?: unknown) => Error;
}>;

export type PostgresqlAuditStream<Event, Row extends PostgresqlRow> = PostgresqlAuditTables & Readonly<{
  /** Throws for a text that is no event. */
  decodeEvent: (value: unknown) => Event;
  /** What the source stores of an event beside its text. */
  identityOf: (event: Event) => Readonly<{ eventId: string; actionId: string; outcome: string }>;
  /** Throws for a row of the sink that is damaged, or of which a column disagrees with its event. */
  decodeRow: (row: Row) => Readonly<{ event: Event }>;
}>;

/** How long a read waits for the delivery of what was stored before it began, and how often it looks. */
export type AuditDeliveryWait = Readonly<{ limitMs: number; intervalMs: number }>;

/**
 * The recovery Worker looks for undelivered events every 250 ms and repeats a failed delivery after a second, so this outlasts
 * one that fails at once. An event whose Worker died waits for its lease of 30 s, and no read does.
 */
export const defaultAuditDeliveryWait: AuditDeliveryWait = { limitMs: 2_000, intervalMs: 100 };

type Status = Readonly<{
  source_head: unknown;
  sink_head: unknown;
  source_count: unknown;
  source_first: unknown;
  source_last: unknown;
  source_sum: unknown;
  sink_count: unknown;
  sink_first: unknown;
  sink_last: unknown;
  sink_sum: unknown;
  exact_coverage: unknown;
  filter_contradicted: unknown;
  page_ordinals: unknown;
}>;

type Page<Row> = Readonly<{ heads: Heads; status: Status; rows: readonly (Row & Readonly<{ ordinal: unknown }>)[] }>;

/**
 * Reads one stream: every look compares all that is stored of it in source and sink, and shows an entry that differs marked in its place.
 *
 * A whole history takes one statement. If its totals differ, the entries that do are searched for and judged one by one, and the same
 * statement then compares everything but them, which has to agree. So whatever the search or a stale hint gives, no entry is left out
 * unnoticed. No connection is held between two statements, and since no entry ever changes, they tell of one and the same history.
 *
 * What the recovery Worker has not copied after the wait is shown from the source. Where the two differ beyond single entries, and exactly
 * one of them holds every entry up to its own head, that one is shown alone. Where both do, nobody decides, and the look is
 * refused, unless the shorter is exactly the beginning of the longer, which is then shown.
 */
export class PostgresqlHistoryReader<Event extends HostedEvent, Row extends PostgresqlRow> {
  readonly #database: Pick<PostgresqlRuntime, "query">;
  readonly #stream: PostgresqlAuditStream<Event, Row>;
  readonly #wait: AuditDeliveryWait;
  readonly #reportDamage: HistoryDamageReport;
  readonly #first: PostgresqlAuditRecord<Event>;
  readonly #second: PostgresqlAuditRecord<Event>;
  /** What earlier looks found damaged, so that the next one does not search the whole history for it again. It is a hint and never believed. */
  #known: readonly number[] = [];
  #told = soundState;

  constructor(database: Pick<PostgresqlRuntime, "query">, stream: PostgresqlAuditStream<Event, Row>, wait: AuditDeliveryWait, reportDamage: HistoryDamageReport) {
    this.#database = database;
    this.#stream = stream;
    this.#wait = wait;
    this.#reportDamage = reportDamage;
    const { name, source, sourceHead, sink, sinkHead, columnsSql, decodeRow } = stream;
    this.#first = new PostgresqlAuditRecord(database, {
      name: `${name} source`, table: source, headTable: sourceHead, columnsSql: `${sourceColumnsSql}, hosting_process_instance_id`,
      copyOf: (row) => sourceCopy(stream, row as SourceRow), contradictsSql: contradictsHostingSql, processOf: (row) => row.hosting_process_instance_id,
    });
    this.#second = new PostgresqlAuditRecord(database, {
      name: `${name} sink`, table: sink, headTable: sinkHead, columnsSql, copyOf: (row) => readableCopy(() => decodeRow(row as Row).event),
      contradictsSql: (filters, parameter) => contradictsFiltersSql(filters, parameter, "strpos"), processOf: () => null,
    });
  }

  /** `signal` ends the wait for the delivery and the search, and no statement. */
  async read(selection: HistorySelection, signal: AbortSignal | undefined): Promise<HistoryReading<Event>> {
    try {
      return await this.#compared(selection, signal);
    } catch (error: unknown) {
      const alone = isUnreadableRecord(error) || standsAtOdds(error) ? await this.#alone(selection, signal) : null;
      if (alone !== null) return alone;
      throw isUnreadableRecord(error) ? this.#stream.unavailable(historyDisagrees(error)) : error;
    }
  }

  async #compared(selection: HistorySelection, signal: AbortSignal | undefined): Promise<HistoryReading<Event>> {
    // Another look can change what is remembered while this one waits, and all of this one has to be about the same entries.
    const known = this.#known;
    const delivered = await this.#delivered(selection, known, signal);
    const { heads } = delivered.page;
    // Where the source lost its last entries with its head, they stand in the sink alone and belong to the history all the same.
    const copied = heads.sink > heads.source ? heads.sink : delivered.copied;
    if (heads.sink > heads.source) await this.#requireNothingBehindHead(this.#first);
    const waiting = await this.#first.entriesBehind(selection, copied, delivered.throughHead, () => { this.#requireGoingOn(signal); });
    if (waiting === null) throw this.#disagrees("holds too many damaged entries that are not copied yet");
    let [page, suspects] = [delivered.page, known];
    if (copied !== delivered.copied || !isWhole(this.#stream, page, suspects)) {
      // The totals of the first record go to its own end, and so lack what is gone there.
      suspects = inOrder([...suspects, ...waiting.notWhole.map(({ ordinal }) => ordinal), ...await this.#differing(selection, heads, signal)]);
      page = await this.#page(selection, suspects, copied);
      if (!isWhole(this.#stream, page, suspects)) throw this.#disagrees("has two records that differ beyond single entries");
    }
    requireEverySelected(this.#stream, page.status, page.rows);
    // What was remembered from behind this look is not about it.
    return await this.#judged(selection, page, waiting, suspects.filter((ordinal) => ordinal <= copied), Math.max(0, delivered.throughHead - copied));
  }

  #requireGoingOn(signal: AbortSignal | undefined): void {
    if (signal?.aborted === true) throw this.#stream.unavailable(signal.reason);
  }

  /** The first statement that finds everything copied that was stored when the first one ran; after the wait, one of what is copied by then. */
  async #delivered(
    selection: HistorySelection, suspects: readonly number[], signal: AbortSignal | undefined,
  ): Promise<Readonly<{ page: Page<Row>; copied: number; throughHead: number }>> {
    const endsAtMs = performance.now() + this.#wait.limitMs;
    let throughHead: number | null = null;
    for (;;) {
      const page = await this.#page(selection, suspects, throughHead);
      const isFirst = throughHead === null;
      throughHead ??= page.heads.source;
      if (page.heads.sink >= throughHead) return { page, copied: throughHead, throughHead };
      if (isFirst) await this.#requireNothingBehindHead(this.#second);
      const leftMs = endsAtMs - performance.now();
      const copied = page.heads.sink;
      if (leftMs <= 0) return { page: await this.#page(selection, suspects, copied), copied, throughHead };
      if (!await pausedFor(Math.min(leftMs, this.#wait.intervalMs), signal)) throw this.#stream.unavailable(signal?.reason);
    }
  }

  /**
   * Ends the comparison at once where the record with the lower head goes on behind it. No delivery repairs that, and without this its
   * entries would count as not copied: a whole history would be waited for and then read for nothing.
   */
  async #requireNothingBehindHead(record: PostgresqlAuditRecord<Event>): Promise<void> {
    if (await record.goesOnBehindHead()) throw this.#disagrees("has a record that goes on behind its own head");
  }

  async #page(selection: HistorySelection, suspects: readonly number[], throughHead: number | null): Promise<Page<Row>> {
    const { rows } = await this.#database.query<Row & Status & Readonly<{ ordinal: unknown }>>(readSql(this.#stream, selection, suspects, throughHead));
    const status = rows[0];
    if (status === undefined) throw this.#disagrees("lacks a head");
    return { heads: decodeHeads(this.#stream, status), status, rows: status.ordinal === null ? [] : rows };
  }

  async #differing({ filters }: HistorySelection, heads: Heads, signal: AbortSignal | undefined): Promise<readonly number[]> {
    const found = await this.#differingUpTo(filters, heads.sink, signal);
    if (found === null) throw this.#disagrees("has two records that differ in too many entries");
    return found;
  }

  async #differingUpTo(filters: HistorySelection["filters"], last: number, signal: AbortSignal | undefined): Promise<readonly number[] | null> {
    try {
      return await differingOrdinals(this.#database, this.#stream, filters, 1, last, signal);
    } catch (error: unknown) {
      throw signal?.aborted === true ? this.#stream.unavailable(signal.reason) : error;
    }
  }

  /** `waits` is the number of entries that are not copied, and `waiting` what they are. */
  async #judged(
    selection: HistorySelection, page: Page<Row>, waiting: RecordReading<Event>, suspects: readonly number[], waits: number,
  ): Promise<HistoryReading<Event>> {
    const { decodeRow } = this.#stream;
    const shown = waiting.entries.map((entry): HistoryEntry<Event> => entry.kind === "whole" ? { ...entry, kind: HistoryMarkKind.NotCopied } : entry);
    // Both records can be alike and damaged alike, or a column that no filter compares.
    const unsound: number[] = [];
    for (const row of page.rows) {
      const ordinal = requireAuditOrdinal(row.ordinal, `ordinal of the ${this.#stream.name}`);
      const event = readableCopy(() => decodeRow(row).event);
      if (event) shown.push({ ordinal, kind: "whole", event });
      else unsound.push(ordinal);
    }
    const asked = [...suspects, ...unsound];
    const judged = asked.length === 0 ? [] : await this.#entries(selection, asked);
    const entries = judged.flatMap(({ entry, isSelectedByColumns }) => selectedEntry(entry, selection, isSelectedByColumns) ?? []);
    const { damaged, missing } = damageOf([...judged.map(({ entry }) => entry), ...waiting.notWhole]);
    const completeness = { comparison: HistoryComparison.Compared, damaged, missing, notCopied: waits - waiting.notWhole.length };
    this.#known = [...judged.map(({ entry }) => entry), ...waiting.notWhole].flatMap(({ kind, ordinal }) => kind === "whole" ? [] : [ordinal]);
    this.#tell(completeness, this.#known);
    return { entries: mergedEntries(shown, entries, selection), completeness };
  }

  /** What the one record shows that can be used; null where none can, or both can and contradict each other. */
  async #alone(selection: HistorySelection, signal: AbortSignal | undefined): Promise<HistoryReading<Event> | null> {
    // One after the other: a second failure beside one that is thrown already would end the whole process.
    const first = await readOr(null, this.#first.alone(selection));
    this.#requireGoingOn(signal);
    const second = await readOr(null, this.#second.alone(selection));
    this.#requireGoingOn(signal);
    const usable = first === null || second === null ? first ?? second : await this.#longer(first, second, signal);
    if (usable === null) return null;
    const { damaged, missing } = damageOf(usable.notWhole);
    const firstHead = usable === first ? usable.head : first?.head ?? await readOr(null, this.#first.head()) ?? 0;
    const completeness = { comparison: HistoryComparison.OneRecordUsable, damaged, missing, notCopied: Math.max(0, firstHead - usable.head) };
    this.#tell(completeness, usable.notWhole.map(({ ordinal }) => ordinal));
    return { entries: usable.entries, completeness };
  }

  /** The longer of two whole records if the other is exactly its beginning, as one is that was put back alone from an older backup. Otherwise null. */
  async #longer<Record extends Readonly<{ head: number }>>(first: Record, second: Record, signal: AbortSignal | undefined): Promise<Record | null> {
    if (first.head === second.head) return null;
    const [shorter, longer] = first.head < second.head ? [first, second] : [second, first];
    return (await readOr(null, this.#differingUpTo([], shorter.head, signal)))?.length === 0 ? longer : null;
  }

  /** `damaged` are the places that are not whole. */
  #tell(completeness: HistoryCompleteness, damaged: readonly number[]): void {
    const state = JSON.stringify([completeness.comparison, damaged, completeness.notCopied > 0]);
    if (state === this.#told) return;
    this.#told = state;
    if (state !== soundState) this.#reportDamage(completeness);
  }

  #disagrees(how: string): Error {
    return this.#stream.unavailable(historyDisagrees(new TypeError(`the ${this.#stream.name} ${how}`)));
  }

  async #entries(
    { filters }: HistorySelection, ordinals: readonly number[],
  ): Promise<readonly Readonly<{ entry: HistoryEntry<Event>; isSelectedByColumns: boolean }>[]> {
    const { source, sink, columnsSql, decodeRow } = this.#stream;
    const sources = await this.#database.query<SourceRow>({
      text: `SELECT ordinal::text AS ordinal, ${sourceColumnsSql} FROM ${source} WHERE ordinal = ANY ($1::bigint[])`,
      values: [ordinals],
    });
    const values: unknown[] = [ordinals];
    const sinks = await this.#database.query<Row & Readonly<{ ordinal: unknown; selected: unknown }>>({
      text: `SELECT ordinal::text AS ordinal, ${columnsSql}, COALESCE(${selectsByFiltersSql(filters, numberedParameters(values))}, false) AS selected
        FROM ${sink} WHERE ordinal = ANY ($1::bigint[])`,
      values,
    });
    const [sourceOf, sinkOf] = [sources.rows, sinks.rows].map((rows) => new Map(rows.map((row) => [Number(row.ordinal), row]))) as
      [Map<number, SourceRow>, Map<number, typeof sinks.rows[number]>];
    return ordinals.toSorted((left, right) => left - right).map((ordinal) => {
      const [first, second] = [sourceOf.get(ordinal), sinkOf.get(ordinal)];
      return {
        entry: judgedEntry(ordinal, first === undefined ? undefined : sourceCopy(this.#stream, first), second === undefined ? undefined : readableCopy(() => decodeRow(second).event)),
        isSelectedByColumns: second?.selected === true,
      };
    });
  }
}

/** What the source holds of an event, null where its text is none or its columns say otherwise. */
export function sourceCopy<Event, Row extends PostgresqlRow>(stream: PostgresqlAuditStream<Event, Row>, row: SourceRow): HistoryCopy<Event> {
  return readableCopy(() => {
    const event = stream.decodeEvent(JSON.parse(String(row.event_json)));
    const { eventId, actionId, outcome } = stream.identityOf(event);
    if (
      JSON.stringify(event) !== row.event_json || outcome !== row.action_outcome ||
      !equalAuditBytes(row.event_id, Buffer.from(eventId)) || !equalAuditBytes(row.action_id, Buffer.from(actionId))
    ) throw new TypeError("the columns of the source disagree with the event");
    return event;
  });
}

export const sourceColumnsSql = "event_id, action_id, action_outcome, event_json";
const soundState = JSON.stringify([HistoryComparison.Compared, [], false]);

/** `read`, or `instead` where the database cannot read what is stored, or what it read is of no use. */
async function readOr<Value>(instead: Value, read: Promise<Value>): Promise<Value> {
  try {
    return await read;
  } catch (error: unknown) {
    if (isUnreadableRecord(error) || error instanceof TypeError) return instead;
    throw error;
  }
}

function standsAtOdds(error: unknown): boolean {
  return error instanceof Error && error.cause instanceof DiagnosedFailure && error.cause.diagnosis === FailureDiagnosis.ActionHistoryDisagrees;
}

function inOrder(ordinals: readonly number[]): readonly number[] {
  return [...new Set(ordinals)].toSorted((left, right) => left - right);
}

export type SourceRow = PostgresqlRow & Readonly<{ ordinal: unknown; event_id: unknown; action_id: unknown; action_outcome: unknown; event_json: unknown }>;

/** The hashes of one stored event, for a sum over many. `contentHashesSql` of source and sink are equal exactly where their contents are. */
export function contentHashesSql(outcomeColumn: string): Readonly<{ events: string; identities: string }> {
  return {
    events: 'hashtextextended(event_json COLLATE "C", ordinal)',
    identities: `hashtextextended((encode(event_id, 'hex') || ' ' || encode(action_id, 'hex') || ' ' || ${outcomeColumn}) COLLATE "C", ordinal)`,
  };
}

/**
 * Each table is read once and by itself: how many events it holds, which, a sum of their contents' hashes, and in the sink also
 * whether the columns by which `filters` select agree with the event, and the ordinals of the page. Only these totals are
 * compared, and only the page's events are then read by their key, which must lead to those very ordinals.
 *
 * A join of the two tables compares the same and is what this avoids: PostgreSQL decides by its estimates how to carry one out,
 * and wrote each event text to temporary files for it (5.0 s for 1,000,000 events, hosted, PostgreSQL 18, 2026-12-29). Here no
 * event leaves the scan that reads it, whatever the estimates and `work_mem` are.
 *
 * A hash of 64 bits hides an accidental change once in 10^19. It is computed for each read and never stored, so its function
 * may change with PostgreSQL. The ordinal seeds it, so an event at another's place differs too.
 *
 * The first value is the head to read through, null for the source head of this statement. The entries `but` are left out of everything.
 */
function readSql(
  stream: PostgresqlAuditTables, { filters, limit, order, afterOrdinal }: HistorySelection, but: readonly number[], throughHead: number | null,
): Readonly<{ text: string; values: readonly unknown[] }> {
  const values: unknown[] = [throughHead, ...(but.length === 0 ? [] : [but])];
  const parameter = numberedParameters(values);
  // No entry stands behind both heads, so one that does is counted even if it was remembered as damaged, and the totals then tell of it.
  const isAsked = but.length === 0 ? "" : "AND (ordinal <> ALL ($2::bigint[]) OR ordinal > (SELECT greatest(source_head, sink_head) FROM heads))";
  const selects = selectsByFiltersSql(filters, parameter);
  const contradicts = contradictsFiltersSql(filters, parameter, "strpos");
  const { begins, direction } = auditPageSql({ ...(order === undefined ? {} : { order }), ...(afterOrdinal === undefined ? {} : { afterOrdinal }) }, parameter);
  const pageLimit = parameter(limit, "limit");
  const isDelivered = "(SELECT sink_head >= through_head FROM heads)";
  const totals = (side: "source" | "sink", outcomeColumn: string) => {
    const { events, identities } = contentHashesSql(outcomeColumn);
    return `count(*)::text AS ${side}_count, min(ordinal)::text AS ${side}_first,
        max(ordinal)::text AS ${side}_last, sum(ordinal)::text AS ${side}_sum,
        sum(${events}) FILTER (WHERE ordinal <= (SELECT sink_head FROM heads)) AS ${side}_events,
        sum(${identities}) FILTER (WHERE ordinal <= (SELECT sink_head FROM heads)) AS ${side}_identities`;
  };
  // `unnest` stands in the select list because PostgreSQL would store its rows first in a FROM clause.
  const text = `
    WITH heads AS MATERIALIZED (
      SELECT source_head.head AS source_head, sink_head.head AS sink_head,
        COALESCE($1::bigint, source_head.head) AS through_head
      FROM ${stream.sourceHead} AS source_head CROSS JOIN ${stream.sinkHead} AS sink_head
      WHERE source_head.singleton = true AND sink_head.singleton = true
    ), source_totals AS MATERIALIZED (
      SELECT ${totals("source", "action_outcome")}
      FROM ${stream.source}
      WHERE ${isDelivered} ${isAsked}
    ), sink_scan AS (
      SELECT ${totals("sink", stream.outcomeColumn)},
        COALESCE(bool_or(${contradicts}), false) AS filter_contradicted,
        array_agg(ordinal) FILTER (WHERE ${selects} AND ${begins} AND ordinal <= (SELECT through_head FROM heads)) AS asked
      FROM ${stream.sink}
      WHERE ${isDelivered} ${isAsked}
    ), sink_totals AS MATERIALIZED (
      SELECT sink_count, sink_first, sink_last, sink_sum, sink_events, sink_identities, filter_contradicted,
        ARRAY(SELECT unnest(asked) AS asked_ordinal ORDER BY asked_ordinal ${direction} LIMIT ${pageLimit}::bigint) AS page
      FROM sink_scan
    ), pages AS MATERIALIZED (
      SELECT page, encode(sha256(convert_to(to_json(page)::text, 'UTF8')), 'hex') AS page_ordinals FROM sink_totals
    )
    SELECT heads.source_head::text AS source_head, heads.sink_head::text AS sink_head,
      source_count, source_first, source_last, source_sum, sink_count, sink_first, sink_last, sink_sum,
      source_events IS NOT DISTINCT FROM sink_events AND source_identities IS NOT DISTINCT FROM sink_identities AS exact_coverage,
      filter_contradicted, page_ordinals, selected.*
    FROM heads CROSS JOIN source_totals CROSS JOIN sink_totals CROSS JOIN pages
    LEFT JOIN LATERAL (
      SELECT ordinal AS order_ordinal, ordinal::text AS ordinal, ${stream.columnsSql}
      FROM ${stream.sink} AS sink
      WHERE sink.ordinal = ANY (pages.page)
    ) AS selected ON true
    ORDER BY selected.order_ordinal ${direction} NULLS LAST
  `;
  return { text, values };
}

type Heads = Readonly<{ source: number; sink: number }>;

function decodeHeads(stream: PostgresqlAuditTables, status: Status): Heads {
  try {
    return { source: decodeAuditInteger(status.source_head, `${stream.name} source head`), sink: decodeAuditInteger(status.sink_head, `${stream.name} sink head`) };
  } catch (error: unknown) {
    throw stream.unavailable(historyDisagrees(error));
  }
}

/** Whether both records hold every entry up to their heads but those of `but`, once and alike, and no column contradicts its event. */
function isWhole(stream: PostgresqlAuditTables, { heads, status }: Page<unknown>, but: readonly number[]): boolean {
  try {
    return status.exact_coverage === true && status.filter_contradicted === false &&
      isPrefix(heads.source, but, status.source_count, status.source_first, status.source_last, status.source_sum) &&
      isPrefix(heads.sink, but, status.sink_count, status.sink_first, status.sink_last, status.sink_sum);
  } catch (error: unknown) {
    throw stream.unavailable(historyDisagrees(error));
  }
}

/** A damaged index of the key can miss an event, or lead to another one than the one asked for. */
function requireEverySelected(stream: PostgresqlAuditTables, status: Status, selected: readonly Readonly<{ ordinal: unknown }>[]): void {
  const ordinals = JSON.stringify(selected.map(({ ordinal }) => Number(ordinal)));
  if (status.page_ordinals !== createHash("sha256").update(ordinals).digest("hex")) {
    throw stream.unavailable(historyDisagrees(new TypeError(`the key of the ${stream.name} does not lead to each event it was asked for`)));
  }
}

/** Whether the time passed; `signal` ends it. */
async function pausedFor(ms: number, signal: AbortSignal | undefined): Promise<boolean> {
  try {
    await pause(ms, undefined, signal === undefined ? {} : { signal });
    return true;
  } catch (error: unknown) {
    if (signal?.aborted === true) return false;
    throw error;
  }
}
