import type { DatabaseSync, SQLInputValue, SQLOutputValue } from "node:sqlite";

import { HistoryComparison, HistoryMarkKind } from "@bpmn-lean/platform-contracts";

import { auditPageSql, contradictsFiltersSql, selectsByFiltersSql } from "./audit-filter.js";
import type { AuditFilter } from "./audit-filter.js";
import { damageOf, maximumDifferingEntries, mergedEntries, readableCopy, selectedEntry } from "./history-entry.js";
import type { HistoryDamageReport, HistoryEntry, HistoryReading, HistorySelection } from "./history-entry.js";

type Row = Record<string, SQLOutputValue>;
/** `isSelectedByColumns` tells what the columns say of an entry, which can differ from its event. */
type Judged<Event> = Readonly<{ entry: HistoryEntry<Event>; isSelectedByColumns: boolean }>;

export type SqliteAuditStream<Event> = Readonly<{
  table: string;
  headTable: string;
  /** Throws for a text that is no event. */
  decodeEvent: (value: unknown) => Event;
  /** Throws for a row that is damaged, or of which a column disagrees with its event. */
  decodeRow: (row: Row) => Readonly<{ ordinal: number; event: Event }>;
  refused: (cause: unknown) => Error;
}>;

/**
 * Reads the one record that the local mode has of an action once it is delivered. The other is in a file of its own and is not compared,
 * so a change that leaves a sound entry is not noticed. An entry that cannot be read or is gone is marked in its place.
 */
export class SqliteHistoryReader<Event> {
  readonly #database: DatabaseSync;
  readonly #stream: SqliteAuditStream<Event>;
  readonly #reportDamage: HistoryDamageReport;
  /** What earlier looks found damaged, so that the count does not depend on the filter of a look. Each judges it anew. */
  #known: readonly number[] = [];

  constructor(database: DatabaseSync, stream: SqliteAuditStream<Event>, reportDamage: HistoryDamageReport) {
    this.#database = database;
    this.#stream = stream;
    this.#reportDamage = reportDamage;
  }

  read(selection: HistorySelection): HistoryReading<Event> {
    this.#database.exec("BEGIN DEFERRED");
    try {
      const reading = this.#read(selection);
      this.#database.exec("COMMIT");
      return reading;
    } catch (error: unknown) {
      if (this.#database.isTransaction) this.#database.exec("ROLLBACK");
      throw error;
    }
  }

  #read(selection: HistorySelection): HistoryReading<Event> {
    const { table, decodeRow } = this.#stream;
    const { filters, limit, order, afterOrdinal } = selection;
    const parameters: SQLInputValue[] = [];
    const selects = selectsByFiltersSql(filters, positional(parameters));
    const page = auditPageSql({ ...(order === undefined ? {} : { order }), ...(afterOrdinal === undefined ? {} : { afterOrdinal }) }, positional(parameters));
    const rows = this.#database.prepare(`SELECT * FROM ${table} WHERE ${selects} AND ${page.begins} ORDER BY ordinal ${page.direction} LIMIT ?`).all(...parameters, limit);
    const missing = this.#missing();
    const suspects = new Set([...this.#known, ...this.#contradicting(filters)]);
    for (const ordinal of missing) suspects.delete(ordinal);
    const whole: HistoryEntry<Event>[] = [];
    for (const row of rows) {
      const ordinal = Number(row.ordinal);
      if (suspects.has(ordinal)) continue;
      const event = readableCopy(() => decodeRow(row).event);
      if (event === null) suspects.add(ordinal);
      else whole.push({ ordinal, kind: "whole", event });
    }
    if (suspects.size + missing.length > maximumDifferingEntries) throw this.#refused("too many entries are damaged or missing");
    const judged: readonly Judged<Event>[] = [
      ...missing.map((ordinal) => ({ entry: { ordinal, kind: HistoryMarkKind.Missing }, isSelectedByColumns: false })),
      ...[...suspects].map((ordinal) => this.#judged(ordinal, filters)),
    ].toSorted((one, other) => one.entry.ordinal - other.entry.ordinal);
    const completeness = { comparison: HistoryComparison.OneRecordRead, ...damageOf(judged.map(({ entry }) => entry)) };
    this.#remember(judged.flatMap(({ entry }) => entry.kind === "whole" ? [] : [entry.ordinal]), completeness);
    const entries = judged.flatMap(({ entry, isSelectedByColumns }) => selectedEntry(entry, selection, isSelectedByColumns) ?? []);
    return { entries: mergedEntries(whole, entries, selection), completeness };
  }

  #remember(damaged: readonly number[], completeness: HistoryReading<Event>["completeness"]): void {
    const isNew = JSON.stringify(damaged) !== JSON.stringify(this.#known);
    this.#known = damaged;
    if (isNew && damaged.length > 0) this.#reportDamage(completeness);
  }

  #missing(): readonly number[] {
    const { table, headTable } = this.#stream;
    const head = this.#database.prepare(`SELECT head FROM ${headTable} WHERE singleton = 1`).get()?.head;
    if (typeof head !== "number") throw this.#refused("the head is absent");
    const { count, last } = this.#database.prepare(`SELECT count(*) AS count, max(ordinal) AS last FROM ${table}`).get()!;
    if (last !== null && Number(last) > head) throw this.#refused("an entry stands behind the head");
    if (count === head) return [];
    const missing: number[] = [];
    let expected = 1;
    for (const row of this.#database.prepare(`SELECT ordinal FROM ${table} UNION ALL SELECT ${String(head + 1)} ORDER BY ordinal`).iterate()) {
      for (; expected < Number(row.ordinal) && missing.length <= maximumDifferingEntries; expected += 1) missing.push(expected);
      expected = Number(row.ordinal) + 1;
    }
    return missing;
  }

  #contradicting(filters: readonly AuditFilter[]): readonly number[] {
    const parameters: SQLInputValue[] = [];
    const contradicts = contradictsFiltersSql(filters, positional(parameters), "instr");
    return this.#database.prepare(`SELECT ordinal FROM ${this.#stream.table} WHERE (${contradicts}) OR NOT json_valid(event_json) LIMIT ?`)
      .all(...parameters, maximumDifferingEntries + 1).map(({ ordinal }) => Number(ordinal));
  }

  /** An event whose columns tell it otherwise is in doubt, since no second record decides. */
  #judged(ordinal: number, filters: readonly AuditFilter[]): Judged<Event> {
    const parameters: SQLInputValue[] = [];
    const selects = selectsByFiltersSql(filters, positional(parameters));
    const row = this.#database.prepare(`SELECT *, (${selects}) AS selected FROM ${this.#stream.table} WHERE ordinal = ?`).get(...parameters, ordinal);
    const isSelectedByColumns = row?.selected === 1;
    const whole = row === undefined ? null : readableCopy(() => this.#stream.decodeRow(row).event);
    if (whole !== null) return { entry: { ordinal, kind: "whole", event: whole }, isSelectedByColumns };
    const event = readableCopy(() => {
      const decoded = this.#stream.decodeEvent(JSON.parse(String(row?.event_json)));
      if (JSON.stringify(decoded) !== row?.event_json) throw new TypeError("the event is not stored as it is written");
      return decoded;
    });
    return {
      entry: event === null ? { ordinal, kind: HistoryMarkKind.Unreadable } : { ordinal, kind: HistoryMarkKind.InDoubt, versions: [event] },
      isSelectedByColumns,
    };
  }

  #refused(why: string): Error {
    return this.#stream.refused(new TypeError(`the audit record ${this.#stream.table} is of no use: ${why}`));
  }
}

function positional(parameters: SQLInputValue[]): (value: string | number) => string {
  return (value) => {
    parameters.push(value);
    return "?";
  };
}
