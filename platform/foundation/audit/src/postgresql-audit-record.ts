import { sqlStateOf } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { auditPageSql } from "./audit-filter.js";
import { maximumDifferingEntries } from "./history-entry.js";
import type { HistoryCopy, HistorySelection } from "./history-entry.js";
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
}>;

/** One of the two records of a stream read by itself, where the other has nothing to compare it with. */
export class PostgresqlAuditRecord<Event> {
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

  /** Whether the record holds every entry up to `head` once, and none behind it. */
  async isComplete(head: number): Promise<boolean> {
    const { rows } = await this.#database.query<PostgresqlRow>({
      text: `SELECT count(*)::text AS own_count, min(ordinal)::text AS first, max(ordinal)::text AS last, sum(ordinal)::text AS sum FROM ${this.#source.table}`,
    });
    const totals = rows[0];
    return totals !== undefined && isPrefix(head, [], totals.own_count, totals.first, totals.last, totals.sum);
  }

  /** The entries behind `after` up to `through` that the record lost, or that are no JSON any more. Null if there are too many. */
  async lost(after: number, through: number): Promise<readonly number[] | null> {
    return await this.#found({
      text: `SELECT place::text AS found FROM generate_series($1::bigint + 1, $2::bigint) AS place LEFT JOIN ${this.#source.table} AS stored_entry ON stored_entry.ordinal = place
        WHERE stored_entry.event_json IS NULL OR stored_entry.event_json IS NOT JSON OBJECT
        ORDER BY place LIMIT ${String(maximumDifferingEntries + 1)}`,
      values: [after, through],
    });
  }

  /** The entries of the whole record that are no JSON any more. Null if there are too many. */
  async unreadable(): Promise<readonly number[] | null> {
    return await this.#found({
      text: `SELECT ordinal::text AS found FROM ${this.#source.table} WHERE event_json IS NOT JSON OBJECT LIMIT ${String(maximumDifferingEntries + 1)}`,
    });
  }

  /** The entries of `selection` behind `after` up to `through`, by what their texts say, and without those of `but`. */
  async entries(
    { filters, order, afterOrdinal, limit }: HistorySelection, after: number, through: number, but: readonly number[],
  ): Promise<readonly Readonly<{ ordinal: number; event: Event | null }>[]> {
    const values: unknown[] = [after, through, but];
    const parameter = numberedParameters(values);
    const tells = filters.reduce((sql, { eventText }) => `${sql} AND strpos(stored.event_json, ${parameter(eventText, null)}) > 0`, "");
    const { begins, direction } = auditPageSql({ ...(order === undefined ? {} : { order }), ...(afterOrdinal === undefined ? {} : { afterOrdinal }) }, parameter);
    const { rows } = await this.#database.query<PostgresqlRow>({
      // The order names the table, because the text of an ordinal goes by the same name.
      text: `SELECT ordinal::text AS ordinal, ${this.#source.columnsSql} FROM ${this.#source.table} AS stored
        WHERE ordinal > $1::bigint AND ordinal <= $2::bigint AND ordinal <> ALL ($3::bigint[])${tells} AND ${begins}
        ORDER BY stored.ordinal ${direction} LIMIT ${parameter(limit, "limit")}::bigint`,
      values,
    });
    return rows.map((row) => ({ ordinal: requireAuditOrdinal(row.ordinal, `ordinal of the ${this.#source.name}`), event: this.#source.copyOf(row) ?? null }));
  }

  async #found(query: Readonly<{ text: string; values?: readonly unknown[] }>): Promise<readonly number[] | null> {
    const { rows } = await this.#database.query<PostgresqlRow>(query);
    return rows.length > maximumDifferingEntries ? null : rows.map(({ found }) => requireAuditOrdinal(found, `place of the ${this.#source.name}`));
  }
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
