import { createHash } from "node:crypto";
import { setTimeout as pause } from "node:timers/promises";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { AuditOrder } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { historyDisagrees } from "./audit-contracts.js";
import { auditPageSql, contradictsFiltersSql, selectsByFiltersSql } from "./audit-filter.js";
import type { AuditFilter } from "./audit-filter.js";
import { decodeAuditInteger, encodeAuditText, requireAuditOrdinal } from "./postgresql-audit-values.js";

/** One stream: where its producer stores the events, where they are delivered to, and how its reads fail. */
export type PostgresqlAuditStream = Readonly<{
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
  contradicted: (cause: unknown) => Error;
}>;

/** How long a read waits for the delivery of what was stored before it began, and how often it looks. */
export type AuditDeliveryWait = Readonly<{ limitMs: number; intervalMs: number }>;

/**
 * The recovery Worker looks for undelivered events every 250 ms and repeats a failed delivery after a second, so this outlasts
 * one that fails at once. An event whose Worker died waits for its lease of 30 s, and no read does.
 */
export const defaultAuditDeliveryWait: AuditDeliveryWait = { limitMs: 2_000, intervalMs: 100 };

export type AuditStreamSelection = Readonly<{
  filters: readonly AuditFilter[];
  order?: AuditOrder;
  afterOrdinal?: number;
  limit: number;
}>;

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

/**
 * Reads the selected events up to the source head of the read's beginning, or fails: every event of the stream has to be
 * delivered up to there, and all that is stored has to be whole and equal in source and sink.
 *
 * The answer comes from one statement and so from one moment. A statement that finds an event undelivered reads neither table;
 * the read sends it again, and no connection is held meanwhile. `signal` ends the wait and no statement.
 */
export async function readPostgresqlAuditStream<Row extends PostgresqlRow>(
  database: Pick<PostgresqlRuntime, "query">,
  stream: PostgresqlAuditStream,
  selection: AuditStreamSelection,
  wait: AuditDeliveryWait,
  signal: AbortSignal | undefined,
): Promise<readonly Row[]> {
  const { text, values } = readSql(stream, selection);
  const endsAtMs = performance.now() + wait.limitMs;
  let throughHead: number | null = null;
  for (;;) {
    const { rows } = await database.query<Row & Status & Readonly<{ ordinal: unknown }>>({ text, values: [...values, throughHead] });
    const status = rows[0];
    if (status === undefined) throw stream.unavailable(historyDisagrees(new TypeError(`a head of the ${stream.name} is absent`)));
    const heads = decodeHeads(stream, status);
    throughHead ??= heads.source;
    if (heads.sink >= throughHead) {
      requireWhole(stream, heads, status);
      const selected = status.ordinal === null ? [] : rows;
      requireEverySelected(stream, status, selected);
      return selected;
    }
    const leftMs = endsAtMs - performance.now();
    if (leftMs <= 0) throw stream.unavailable(new DiagnosedFailure(FailureDiagnosis.ActionHistoryUndelivered));
    if (!await pausedFor(Math.min(leftMs, wait.intervalMs), signal)) throw stream.unavailable(signal?.reason);
  }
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
 * The last value is the head to read through, null for the source head of this statement.
 */
function readSql(stream: PostgresqlAuditStream, { filters, limit, ...order }: AuditStreamSelection): Readonly<{ text: string; values: readonly unknown[] }> {
  const values: unknown[] = [];
  const parameter = numbered(values);
  const selects = selectsByFiltersSql(filters, parameter);
  const contradicts = contradictsFiltersSql(filters, parameter, "strpos");
  const { begins, direction } = auditPageSql(order, parameter);
  const pageLimit = parameter(limit, "limit");
  const isDelivered = "(SELECT sink_head BETWEEN through_head AND source_head FROM heads)";
  const totals = (side: "source" | "sink", outcomeColumn: string) => `count(*)::text AS ${side}_count, min(ordinal)::text AS ${side}_first,
        max(ordinal)::text AS ${side}_last, sum(ordinal)::text AS ${side}_sum,
        sum(hashtextextended(event_json COLLATE "C", ordinal)) FILTER (WHERE ordinal <= (SELECT sink_head FROM heads)) AS ${side}_events,
        sum(hashtextextended((encode(event_id, 'hex') || ' ' || encode(action_id, 'hex') || ' ' || ${outcomeColumn}) COLLATE "C", ordinal))
          FILTER (WHERE ordinal <= (SELECT sink_head FROM heads)) AS ${side}_identities`;
  // `unnest` stands in the select list because PostgreSQL would store its rows first in a FROM clause.
  const text = `
    WITH heads AS MATERIALIZED (
      SELECT source_head.head AS source_head, sink_head.head AS sink_head,
        COALESCE($${values.length + 1}::bigint, source_head.head) AS through_head
      FROM ${stream.sourceHead} AS source_head CROSS JOIN ${stream.sinkHead} AS sink_head
      WHERE source_head.singleton = true AND sink_head.singleton = true
    ), source_totals AS MATERIALIZED (
      SELECT ${totals("source", "action_outcome")}
      FROM ${stream.source}
      WHERE ${isDelivered}
    ), sink_scan AS (
      SELECT ${totals("sink", stream.outcomeColumn)},
        COALESCE(bool_or(${contradicts}), false) AS filter_contradicted,
        array_agg(ordinal) FILTER (WHERE ${selects} AND ${begins} AND ordinal <= (SELECT through_head FROM heads)) AS asked
      FROM ${stream.sink}
      WHERE ${isDelivered}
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

function requireWhole(stream: PostgresqlAuditStream, heads: Heads, status: Status): void {
  try {
    if (
      status.exact_coverage !== true || heads.sink > heads.source ||
      !isPrefix(heads.source, status.source_count, status.source_first, status.source_last, status.source_sum) ||
      !isPrefix(heads.sink, status.sink_count, status.sink_first, status.sink_last, status.sink_sum)
    ) throw new TypeError(`${stream.name} sink is not an exact source prefix`);
  } catch (error: unknown) {
    throw stream.unavailable(historyDisagrees(error));
  }
  if (status.filter_contradicted !== false) {
    throw stream.contradicted(new TypeError(`stored ${stream.name} columns disagree with event JSON`));
  }
}

/** The sum finds an ordinal that stands twice, which the count would take for one that is missing. */
function isPrefix(head: number, count: unknown, first: unknown, last: unknown, sum: unknown): boolean {
  return head === 0
    ? decodeAuditInteger(count, "audit event count") === 0 && first === null && last === null && sum === null
    : decodeAuditInteger(count, "audit event count") === head &&
      requireAuditOrdinal(first, "audit first ordinal") === 1 &&
      requireAuditOrdinal(last, "audit last ordinal") === head &&
      sum === String(BigInt(head) * (BigInt(head) + 1n) / 2n);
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
function numbered(values: unknown[]): (value: string | number, column: string | null) => string {
  return (value, column) => {
    values.push(typeof value === "string" && column !== null && column !== "action_kind" ? encodeAuditText(value, column) : value);
    return `$${values.length}`;
  };
}
