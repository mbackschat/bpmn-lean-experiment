import { HistoryMarkKind } from "@bpmn-lean/platform-contracts";
import { sqlStateOf } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { auditPageSql, selectsByHosting, unjudgedSql } from "./audit-filter.js";
import type { AuditFilter } from "./audit-filter.js";
import { maximumDifferingEntries, mergedEntries, namesItsProcess, selectedEntry } from "./history-entry.js";
import type { HistoryCopy, HistoryEntry, HistorySelection, HostedEvent } from "./history-entry.js";
import { decodeAuditInteger, numberedParameters, requireAuditOrdinal } from "./postgresql-audit-values.js";

/** Whether `error` is PostgreSQL's answer that it cannot read what is stored: damaged pages (class XX) or a disk that fails (class 58). */
export function isUnreadableRecord(error: unknown): boolean {
  return /^(?:XX|58)/u.test(sqlStateOf(error) ?? "");
}

export type AuditRecordSource<Event> = Readonly<{
  /** The stream and which of its two records this is. */
  name: string;
  table: string;
  headTable: string;
  columnsSql: string;
  copyOf: (row: PostgresqlRow) => HistoryCopy<Event>;
  /** Where the columns say something else about `filters` than the text. */
  contradictsSql: (filters: readonly AuditFilter[], parameter: ReturnType<typeof numberedParameters>) => string;
  /** The process that a row names beside an event, null where `copyOf` has compared it or the row names none. */
  processOf: (row: PostgresqlRow) => unknown;
}>;

/** What one record shows of a selection, and every entry in it that is not whole, whomever that concerns. */
export type RecordReading<Event> = Readonly<{ entries: readonly HistoryEntry<Event>[]; notWhole: readonly HistoryEntry<Event>[] }>;

/** How many entries are read and judged at once. */
const portionLength = 1_000;

/** One of the two records of a stream read by itself, where the other has nothing to compare it with. */
export class PostgresqlAuditRecord<Event extends HostedEvent> {
  readonly #database: Pick<PostgresqlRuntime, "query">;
  readonly #source: AuditRecordSource<Event>;

  constructor(database: Pick<PostgresqlRuntime, "query">, source: AuditRecordSource<Event>) {
    this.#database = database;
    this.#source = source;
  }

  /** How far the record says that it goes. */
  async head(): Promise<number | null> {
    const { rows } = await this.#database.query<PostgresqlRow>({ text: `SELECT head::text AS own_head FROM ${this.#source.headTable} WHERE singleton = true` });
    return rows[0] === undefined ? null : decodeAuditInteger(rows[0].own_head, `head of the ${this.#source.name}`);
  }

  /**
   * Reads and judges every entry behind `after` up to `through`. A filter cannot tell of a damaged entry whom it concerns, and nothing else
   * tells of it here, so none is left out by its text alone. Null if too many are not whole. `goesOn` throws where nobody waits any more.
   */
  async everyEntry(selection: HistorySelection, after: number, through: number, goesOn: () => void): Promise<RecordReading<Event> | null> {
    let entries: readonly HistoryEntry<Event>[] = [];
    const notWhole: HistoryEntry<Event>[] = [];
    for (let from = after + 1; from <= through; from += portionLength) {
      goesOn();
      const to = Math.min(from + portionLength - 1, through);
      const rows = await this.#rows({ text: "ordinal BETWEEN $1::bigint AND $2::bigint", values: [from, to] });
      const judged = Array.from({ length: to - from + 1 }, (_, index) => this.#judged(from + index, rows.get(from + index), selection));
      notWhole.push(...judged.flatMap(({ entry }) => entry.kind === "whole" ? [] : [entry]));
      if (notWhole.length > maximumDifferingEntries) return null;
      entries = mergedEntries(entries, selectedOf(judged, selection), selection);
    }
    return { entries, notWhole };
  }

  /**
   * What the record shows without the other, null where it does not hold every entry up to its head once or too many are damaged. Its texts
   * are read whatever the plan is: PostgreSQL can count entries in the index alone and so say nothing of a page that it cannot read.
   */
  async alone(selection: HistorySelection): Promise<RecordReading<Event> & Readonly<{ head: number }> | null> {
    const head = await this.#wholeHead();
    if (head === null) return null;
    const values: unknown[] = [];
    const parameter = numberedParameters(values);
    const { rows: found } = await this.#database.query<PostgresqlRow>({
      text: `SELECT ordinal::text AS found FROM ${this.#source.table}
        WHERE (${unjudgedSql(selection.filters, parameter)} OR ${this.#source.contradictsSql(selection.filters, parameter)})
          AND ordinal <= ${parameter(head, "ordinal")}::bigint
        LIMIT ${String(maximumDifferingEntries + 1)}`,
      values,
    });
    if (found.length > maximumDifferingEntries) return null;
    const suspects = found.map(({ found: place }) => requireAuditOrdinal(place, `place of the ${this.#source.name}`));
    const rows = suspects.length === 0 ? new Map<number, PostgresqlRow>() : await this.#rows({ text: "ordinal = ANY ($1::bigint[])", values: [suspects] });
    const judged = [...suspects.map((ordinal) => [ordinal, rows.get(ordinal)] as const), ...await this.#page(selection, head, suspects)]
      .map(([ordinal, row]) => this.#judged(ordinal, row, selection));
    return { head, entries: mergedEntries([], selectedOf(judged, selection), selection), notWhole: judged.flatMap(({ entry }) => entry.kind === "whole" ? [] : [entry]) };
  }

  /** The head if the record holds every entry up to it once and none behind it. One statement reads both, since an action can be stored between two. */
  async #wholeHead(): Promise<number | null> {
    const { rows } = await this.#database.query<PostgresqlRow>({
      text: `SELECT own.head::text AS own_head, totals.* FROM ${this.#source.headTable} AS own CROSS JOIN (
        SELECT count(*)::text AS own_count, min(ordinal)::text AS first, max(ordinal)::text AS last, sum(ordinal)::text AS sum FROM ${this.#source.table}
      ) AS totals WHERE own.singleton = true`,
    });
    const totals = rows[0];
    if (totals === undefined) return null;
    const head = decodeAuditInteger(totals.own_head, `head of the ${this.#source.name}`);
    return isPrefix(head, [], totals.own_count, totals.first, totals.last, totals.sum) ? head : null;
  }

  /** The entries up to `head` whose texts `selection` selects, without those of `but`. */
  async #page({ filters, order, afterOrdinal, limit }: HistorySelection, head: number, but: readonly number[]): Promise<ReadonlyMap<number, PostgresqlRow>> {
    const values: unknown[] = [but];
    const parameter = numberedParameters(values);
    const tells = filters.reduce((sql, { eventText }) => `${sql} AND strpos(stored.event_json, ${parameter(eventText, null)}) > 0`, "");
    const { begins, direction } = auditPageSql({ ...(order === undefined ? {} : { order }), ...(afterOrdinal === undefined ? {} : { afterOrdinal }) }, parameter);
    // The order names the table, because the text of an ordinal goes by the same name.
    return await this.#rows({ text: `ordinal <> ALL ($1::bigint[])${tells} AND ${begins} AND ordinal <= ${parameter(head, "ordinal")}::bigint ORDER BY stored.ordinal ${direction} LIMIT ${parameter(limit, "limit")}::bigint`, values });
  }

  async #rows({ text, values }: Readonly<{ text: string; values: readonly unknown[] }>): Promise<ReadonlyMap<number, PostgresqlRow>> {
    const { rows } = await this.#database.query<PostgresqlRow>({
      text: `SELECT ordinal::text AS ordinal, ${this.#source.columnsSql} FROM ${this.#source.table} AS stored WHERE ${text}`, values,
    });
    return new Map(rows.map((row) => [requireAuditOrdinal(row.ordinal, `ordinal of the ${this.#source.name}`), row]));
  }

  #judged(ordinal: number, row: PostgresqlRow | undefined, { filters }: HistorySelection): Judged<Event> {
    if (row === undefined) return { entry: { ordinal, kind: HistoryMarkKind.Missing }, isSelectedByColumns: false };
    const event = this.#source.copyOf(row);
    if (!event) return { entry: { ordinal, kind: HistoryMarkKind.Unreadable }, isSelectedByColumns: false };
    const process = this.#source.processOf(row);
    if (namesItsProcess(process, event)) return { entry: { ordinal, kind: "whole", event }, isSelectedByColumns: false };
    return {
      entry: { ordinal, kind: HistoryMarkKind.InDoubt, versions: [event] },
      isSelectedByColumns: process instanceof Uint8Array && selectsByHosting(filters, JSON.stringify(event), process),
    };
  }
}

type Judged<Event> = Readonly<{ entry: HistoryEntry<Event>; isSelectedByColumns: boolean }>;

function selectedOf<Event>(judged: readonly Judged<Event>[], selection: HistorySelection): readonly HistoryEntry<Event>[] {
  return judged.flatMap(({ entry, isSelectedByColumns }) => selectedEntry(entry, selection, isSelectedByColumns) ?? []);
}

/** Whether totals are those of every entry up to `head` but `but`, each once. The sum finds an ordinal that stands twice, which the count would take for one that is missing. */
export function isPrefix(head: number, but: readonly number[], count: unknown, first: unknown, last: unknown, sum: unknown): boolean {
  const left = new Set(but.filter((ordinal) => ordinal <= head));
  if (decodeAuditInteger(count, "audit event count") !== head - left.size) return false;
  if (head === left.size) return first === null && last === null && sum === null;
  let [from, to] = [1, head];
  while (left.has(from)) from += 1;
  while (left.has(to)) to -= 1;
  const total = [...left].reduce((rest, ordinal) => rest - BigInt(ordinal), BigInt(head) * (BigInt(head) + 1n) / 2n);
  return requireAuditOrdinal(first, "audit first ordinal") === from && requireAuditOrdinal(last, "audit last ordinal") === to && sum === String(total);
}
