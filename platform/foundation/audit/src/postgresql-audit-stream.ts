import { createHash } from "node:crypto";
import { setTimeout as pause } from "node:timers/promises";

import { DiagnosedFailure, FailureDiagnosis, HistoryComparison } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { historyDisagrees } from "./audit-contracts.js";
import { auditPageSql, contradictsFiltersSql, selectsByFiltersSql } from "./audit-filter.js";
import { damageOf, judgedEntry, readableCopy, mergedEntries, selectedEntry } from "./history-entry.js";
import type { HistoryCopy, HistoryDamageReport, HistoryEntry, HistoryReading, HistorySelection } from "./history-entry.js";
import { differingOrdinals } from "./postgresql-audit-differences.js";
import { decodeAuditInteger, encodeAuditText, equalAuditBytes, requireAuditOrdinal } from "./postgresql-audit-values.js";

/** One stream: where its producer stores the events, where they are delivered to, and how its reads fail. */
export type PostgresqlAuditStream<Event = unknown, Row extends PostgresqlRow = PostgresqlRow> = Readonly<{
  name: string;
  source: string;
  sourceHead: string;
  sink: string;
  sinkHead: string;
  /** The sink's column for what the source calls `action_outcome`. */
  outcomeColumn: "action_outcome" | "outcome";
  /** What a read returns of an event beside its ordinal. */
  columnsSql: string;
  /** Throws for a text that is no event. */
  decodeEvent: (value: unknown) => Event;
  /** What the source stores of an event beside its text. */
  identityOf: (event: Event) => Readonly<{ eventId: string; actionId: string; outcome: string }>;
  /** Throws for a row of the sink that is damaged, or of which a column disagrees with its event. */
  decodeRow: (row: Row) => Readonly<{ event: Event }>;
  unavailable: (cause?: unknown) => Error;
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
 */
export class PostgresqlHistoryReader<Event, Row extends PostgresqlRow> {
  readonly #database: Pick<PostgresqlRuntime, "query">;
  readonly #stream: PostgresqlAuditStream<Event, Row>;
  readonly #wait: AuditDeliveryWait;
  readonly #reportDamage: HistoryDamageReport;
  /** What earlier looks found damaged, so that the next one does not search the whole history for it again. It is a hint and never believed. */
  #known: readonly number[] = [];

  constructor(database: Pick<PostgresqlRuntime, "query">, stream: PostgresqlAuditStream<Event, Row>, wait: AuditDeliveryWait, reportDamage: HistoryDamageReport) {
    this.#database = database;
    this.#stream = stream;
    this.#wait = wait;
    this.#reportDamage = reportDamage;
  }

  /** `signal` ends the wait for the delivery and the search, and no statement. */
  async read(selection: HistorySelection, signal: AbortSignal | undefined): Promise<HistoryReading<Event>> {
    let suspects = this.#known;
    let page = await this.#delivered(selection, suspects, signal);
    if (!isWhole(this.#stream, page, suspects)) {
      if (page.heads.sink > page.heads.source) throw this.#stream.unavailable(historyDisagrees(new TypeError(`the ${this.#stream.name} holds more than its source`)));
      suspects = await this.#differing(selection, page.heads, suspects, signal);
      page = await this.#page(selection, suspects, page.heads.sink);
      if (!isWhole(this.#stream, page, suspects)) throw this.#stream.unavailable(historyDisagrees(new TypeError(`the two records of the ${this.#stream.name} differ beyond single entries`)));
    }
    requireEverySelected(this.#stream, page.status, page.rows);
    return await this.#judged(selection, page, suspects);
  }

  /** The first statement that finds everything delivered that was stored when the first one ran. */
  async #delivered(selection: HistorySelection, suspects: readonly number[], signal: AbortSignal | undefined): Promise<Page<Row>> {
    const endsAtMs = performance.now() + this.#wait.limitMs;
    let throughHead: number | null = null;
    for (;;) {
      const page = await this.#page(selection, suspects, throughHead);
      throughHead ??= page.heads.source;
      if (page.heads.sink >= throughHead) return page;
      const leftMs = endsAtMs - performance.now();
      if (leftMs <= 0) throw this.#stream.unavailable(new DiagnosedFailure(FailureDiagnosis.ActionHistoryUndelivered));
      if (!await pausedFor(Math.min(leftMs, this.#wait.intervalMs), signal)) throw this.#stream.unavailable(signal?.reason);
    }
  }

  async #page(selection: HistorySelection, suspects: readonly number[], throughHead: number | null): Promise<Page<Row>> {
    const { rows } = await this.#database.query<Row & Status & Readonly<{ ordinal: unknown }>>(readSql(this.#stream, selection, suspects, throughHead));
    const status = rows[0];
    if (status === undefined) throw this.#stream.unavailable(historyDisagrees(new TypeError(`a head of the ${this.#stream.name} is absent`)));
    return { heads: decodeHeads(this.#stream, status), status, rows: status.ordinal === null ? [] : rows };
  }

  async #differing({ filters }: HistorySelection, heads: Heads, known: readonly number[], signal: AbortSignal | undefined): Promise<readonly number[]> {
    let found: readonly number[] | null;
    try {
      found = await differingOrdinals(this.#database, this.#stream, filters, 1, heads.sink, signal);
    } catch (error: unknown) {
      throw signal?.aborted === true ? this.#stream.unavailable(signal.reason) : error;
    }
    if (found === null) throw this.#stream.unavailable(historyDisagrees(new TypeError(`too many entries of the ${this.#stream.name} differ`)));
    return [...new Set([...known, ...found])].toSorted((left, right) => left - right);
  }

  async #judged(selection: HistorySelection, page: Page<Row>, suspects: readonly number[]): Promise<HistoryReading<Event>> {
    const { decodeRow } = this.#stream;
    const whole: HistoryEntry<Event>[] = [];
    // Both records can be alike and damaged alike, or a column that no filter compares.
    const unsound: number[] = [];
    for (const row of page.rows) {
      const ordinal = requireAuditOrdinal(row.ordinal, `ordinal of the ${this.#stream.name}`);
      const event = readableCopy(() => decodeRow(row).event);
      if (event) whole.push({ ordinal, kind: "whole", event });
      else unsound.push(ordinal);
    }
    const asked = [...suspects, ...unsound];
    if (asked.length === 0) return { entries: whole, completeness: { comparison: HistoryComparison.Compared, damaged: 0, missing: 0 } };
    const judged = await this.#entries(selection, asked);
    const entries = judged.flatMap(({ entry, isSelectedByColumns }) => selectedEntry(entry, selection, isSelectedByColumns) ?? []);
    const completeness = { comparison: HistoryComparison.Compared, ...damageOf(judged.map(({ entry }) => entry)) };
    const damaged = judged.flatMap(({ entry }) => entry.kind === "whole" ? [] : [entry.ordinal]);
    const isNew = JSON.stringify(damaged) !== JSON.stringify(this.#known);
    this.#known = damaged;
    if (isNew && damaged.length > 0) this.#reportDamage(completeness);
    return { entries: mergedEntries(whole, entries, selection), completeness };
  }

  async #entries(
    { filters }: HistorySelection, ordinals: readonly number[],
  ): Promise<readonly Readonly<{ entry: HistoryEntry<Event>; isSelectedByColumns: boolean }>[]> {
    const { source, sink, columnsSql, decodeRow } = this.#stream;
    const sources = await this.#database.query<SourceRow>({
      text: `SELECT ordinal::text AS ordinal, event_id, action_id, action_outcome, event_json FROM ${source} WHERE ordinal = ANY ($1::bigint[])`,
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
        entry: judgedEntry(ordinal, first === undefined ? undefined : this.#sourceCopy(first), second === undefined ? undefined : readableCopy(() => decodeRow(second).event)),
        isSelectedByColumns: second?.selected === true,
      };
    });
  }

  #sourceCopy(row: SourceRow): HistoryCopy<Event> {
    return readableCopy(() => {
      const event = this.#stream.decodeEvent(JSON.parse(String(row.event_json)));
      const { eventId, actionId, outcome } = this.#stream.identityOf(event);
      if (
        JSON.stringify(event) !== row.event_json || outcome !== row.action_outcome ||
        !equalAuditBytes(row.event_id, Buffer.from(eventId)) || !equalAuditBytes(row.action_id, Buffer.from(actionId))
      ) throw new TypeError("the columns of the source disagree with the event");
      return event;
    });
  }
}

type SourceRow = PostgresqlRow & Readonly<{ ordinal: unknown; event_id: unknown; action_id: unknown; action_outcome: unknown; event_json: unknown }>;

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
  stream: PostgresqlAuditStream, { filters, limit, order, afterOrdinal }: HistorySelection, but: readonly number[], throughHead: number | null,
): Readonly<{ text: string; values: readonly unknown[] }> {
  const values: unknown[] = [throughHead, ...(but.length === 0 ? [] : [but])];
  const parameter = numberedParameters(values);
  const isAsked = but.length === 0 ? "" : "AND ordinal <> ALL ($2::bigint[])";
  const selects = selectsByFiltersSql(filters, parameter);
  const contradicts = contradictsFiltersSql(filters, parameter, "strpos");
  const { begins, direction } = auditPageSql({ ...(order === undefined ? {} : { order }), ...(afterOrdinal === undefined ? {} : { afterOrdinal }) }, parameter);
  const pageLimit = parameter(limit, "limit");
  const isDelivered = "(SELECT sink_head BETWEEN through_head AND source_head FROM heads)";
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

function decodeHeads(stream: PostgresqlAuditStream, status: Status): Heads {
  try {
    return { source: decodeAuditInteger(status.source_head, `${stream.name} source head`), sink: decodeAuditInteger(status.sink_head, `${stream.name} sink head`) };
  } catch (error: unknown) {
    throw stream.unavailable(historyDisagrees(error));
  }
}

/** Whether both records hold every entry up to their heads but those of `but`, once and alike, and no column contradicts its event. */
function isWhole(stream: PostgresqlAuditStream, { heads, status }: Page<unknown>, but: readonly number[]): boolean {
  try {
    return status.exact_coverage === true && status.filter_contradicted === false && heads.sink <= heads.source &&
      isPrefix(heads.source, but, status.source_count, status.source_first, status.source_last, status.source_sum) &&
      isPrefix(heads.sink, but, status.sink_count, status.sink_first, status.sink_last, status.sink_sum);
  } catch (error: unknown) {
    throw stream.unavailable(historyDisagrees(error));
  }
}

/** The sum finds an ordinal that stands twice, which the count would take for one that is missing. */
function isPrefix(head: number, but: readonly number[], count: unknown, first: unknown, last: unknown, sum: unknown): boolean {
  const left = new Set(but.filter((ordinal) => ordinal <= head));
  if (decodeAuditInteger(count, "audit event count") !== head - left.size) return false;
  if (head === left.size) return first === null && last === null && sum === null;
  let [from, to] = [1, head];
  while (left.has(from)) from += 1;
  while (left.has(to)) to -= 1;
  const total = [...left].reduce((rest, ordinal) => rest - BigInt(ordinal), BigInt(head) * (BigInt(head) + 1n) / 2n);
  return requireAuditOrdinal(first, "audit first ordinal") === from && requireAuditOrdinal(last, "audit last ordinal") === to && sum === String(total);
}

/** A damaged index of the key can miss an event, or lead to another one than the one asked for. */
function requireEverySelected(stream: PostgresqlAuditStream, status: Status, selected: readonly Readonly<{ ordinal: unknown }>[]): void {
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

/** Identity columns are bytea; the action kind is text, and so is what is searched for in the event. */
export function numberedParameters(values: unknown[]): (value: string | number, column: string | null) => string {
  return (value, column) => {
    values.push(typeof value === "string" && column !== null && column !== "action_kind" ? encodeAuditText(value, column) : value);
    return `$${values.length}`;
  };
}
