import { setTimeout as pause } from "node:timers/promises";

import type { AuditOrder } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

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
 * one failure. An event whose Worker died waits for its lease of 30 s, and no read does.
 */
export const defaultAuditDeliveryWait: AuditDeliveryWait = { limitMs: 2_000, intervalMs: 100 };

export type AuditStreamSelection = Readonly<{
  filters: readonly AuditFilter[];
  order?: AuditOrder;
  afterOrdinal?: number;
  /** Absent for a read of every event that the filters let in. */
  limit?: number;
}>;

type Status = Readonly<{
  source_head: unknown;
  sink_head: unknown;
  source_count: unknown;
  source_first: unknown;
  source_last: unknown;
  sink_count: unknown;
  sink_first: unknown;
  sink_last: unknown;
  exact_coverage: unknown;
  filter_contradicted: unknown;
  matching_events: unknown;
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
    if (status === undefined) throw stream.unavailable();
    const heads = decodeHeads(stream, status);
    throughHead ??= heads.source;
    if (heads.sink >= throughHead) {
      requireWhole(stream, heads, status);
      const selected = status.ordinal === null ? [] : rows;
      requireEverySelected(stream, status, selected.length);
      return selected;
    }
    const leftMs = endsAtMs - performance.now();
    if (leftMs <= 0 || !await pausedFor(Math.min(leftMs, wait.intervalMs), signal)) {
      throw stream.unavailable(new TypeError(`${stream.name} event ${throughHead} is not delivered yet`));
    }
  }
}

/**
 * `selected` reads the events by an index. `checked` reads both tables once: it compares every event with its source and with
 * the columns by which `filters` select, and it counts by itself what `selected` must have found, so that an index that lost an
 * entry hides no event. The last value is the head to read through, null for the source head of this statement.
 */
function readSql(stream: PostgresqlAuditStream, { filters, limit, ...page }: AuditStreamSelection): Readonly<{ text: string; values: readonly unknown[] }> {
  const values: unknown[] = [];
  const parameter = numbered(values);
  const selects = selectsByFiltersSql(filters, parameter);
  const contradicts = contradictsFiltersSql(filters, parameter, "strpos");
  const { begins, direction } = auditPageSql(page, parameter);
  const limitSql = limit === undefined ? null : `${parameter(limit, "limit")}::bigint`;
  const [nearest, farthest] = direction === "DESC" ? [">=", "min"] as const : ["<=", "max"] as const;
  // A full page says nothing of the events behind its last one.
  const inPage = limitSql === null ? "true" : `COALESCE(ordinal ${nearest} (SELECT ${farthest}(order_ordinal) FROM selected HAVING count(*) >= ${limitSql}), true)`;
  const isAsked = `${selects} AND ${begins} AND ordinal <= (SELECT through_head FROM heads)`;
  const isDelivered = "(SELECT sink_head BETWEEN through_head AND source_head FROM heads)";
  const text = `
    WITH heads AS MATERIALIZED (
      SELECT source_head.head AS source_head, sink_head.head AS sink_head,
        COALESCE($${values.length + 1}::bigint, source_head.head) AS through_head
      FROM ${stream.sourceHead} AS source_head CROSS JOIN ${stream.sinkHead} AS sink_head
      WHERE source_head.singleton = true AND sink_head.singleton = true
    ), selected AS MATERIALIZED (
      SELECT ordinal AS order_ordinal, ordinal::text AS ordinal, ${stream.columnsSql}
      FROM ${stream.sink} AS sink
      WHERE ${isDelivered} AND ${isAsked}
      ORDER BY sink.ordinal ${direction}
      ${limitSql === null ? "" : `LIMIT ${limitSql}`}
    ), checked AS (
      SELECT count(source_ordinal)::text AS source_count, min(source_ordinal)::text AS source_first, max(source_ordinal)::text AS source_last,
        count(ordinal)::text AS sink_count, min(ordinal)::text AS sink_first, max(ordinal)::text AS sink_last,
        COALESCE(bool_and(CASE
          WHEN ordinal IS NULL THEN source_ordinal > (SELECT sink_head FROM heads)
          ELSE (source_event_id = event_id AND source_action_id = action_id AND source_outcome = ${stream.outcomeColumn} AND source_event_json = event_json) IS TRUE
        END), true) AS exact_coverage,
        COALESCE(bool_or(${contradicts}), false) AS filter_contradicted,
        count(*) FILTER (WHERE ${isAsked} AND ${inPage})::text AS matching_events
      FROM (
        SELECT ordinal AS source_ordinal, event_id AS source_event_id, action_id AS source_action_id, action_outcome AS source_outcome, event_json AS source_event_json
        FROM ${stream.source}
      ) AS source
      FULL JOIN ${stream.sink} AS sink ON sink.ordinal = source.source_ordinal
      WHERE ${isDelivered}
    )
    SELECT heads.source_head::text AS source_head, heads.sink_head::text AS sink_head, checked.*, selected.*
    FROM heads CROSS JOIN checked LEFT JOIN selected ON true
    ORDER BY selected.order_ordinal ${direction} NULLS LAST
  `;
  return { text, values };
}

type Heads = Readonly<{ source: number; sink: number }>;

function decodeHeads(stream: PostgresqlAuditStream, status: Status): Heads {
  try {
    return { source: decodeAuditInteger(status.source_head, `${stream.name} source head`), sink: decodeAuditInteger(status.sink_head, `${stream.name} sink head`) };
  } catch (error: unknown) {
    throw stream.unavailable(error);
  }
}

function requireWhole(stream: PostgresqlAuditStream, heads: Heads, status: Status): void {
  try {
    if (
      status.exact_coverage !== true || heads.sink > heads.source ||
      !isPrefix(heads.source, status.source_count, status.source_first, status.source_last) ||
      !isPrefix(heads.sink, status.sink_count, status.sink_first, status.sink_last)
    ) throw new TypeError(`${stream.name} sink is not an exact source prefix`);
  } catch (error: unknown) {
    throw stream.unavailable(error);
  }
  if (status.filter_contradicted !== false) {
    throw stream.contradicted(new TypeError(`stored ${stream.name} columns disagree with event JSON`));
  }
}

function isPrefix(head: number, count: unknown, first: unknown, last: unknown): boolean {
  return head === 0
    ? decodeAuditInteger(count, "audit event count") === 0 && first === null && last === null
    : decodeAuditInteger(count, "audit event count") === head &&
      requireAuditOrdinal(first, "audit first ordinal") === 1 &&
      requireAuditOrdinal(last, "audit last ordinal") === head;
}

function requireEverySelected(stream: PostgresqlAuditStream, status: Status, selected: number): void {
  try {
    if (decodeAuditInteger(status.matching_events, "audit matching event count") !== selected) {
      throw new TypeError(`the ${stream.name} index does not hold every event`);
    }
  } catch (error: unknown) {
    throw stream.unavailable(error);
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
