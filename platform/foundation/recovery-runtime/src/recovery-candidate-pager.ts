import type {
  PostgresqlRow,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import { recoveryBounds } from "./recovery-contracts.js";
import type { RecoveryCandidatePage } from "./recovery-contracts.js";
import { validateBoundedInteger } from "./recovery-values.js";

/** Everything one family could recover now, described without an order or a limit. */
export type RecoveryCandidatePopulation = Readonly<{
  family: string;
  /** A SELECT without parameters that returns at least the key columns. */
  text: string;
  /** The columns that together identify one member, never null, in the order the pages follow. */
  keyColumns: readonly [string, ...string[]];
  /** The lease key of one member; by default the bytes of its only key column. */
  itemKey?: (row: PostgresqlRow) => Uint8Array;
}>;

/**
 * Makes every candidate page of the recovery families, each family's walking its population in a cycle.
 *
 * A page continues after the last member of the family's previous page and wraps at the end, because a
 * member may stay a candidate for good, as an open instance or a permanently failed item does, and a
 * page that always began at the lowest key would never reach those behind it. The place lives with
 * this pager, so its owner keeps one for as long as it polls, and a restarted worker begins again at
 * the lowest key. A page is returned in key order, holds each member once, and has detached keys.
 */
export class RecoveryCandidatePager {
  /** The key of the last member of each family's previous page, in the cycle's order. */
  readonly #places = new Map<string, readonly unknown[]>();

  async page(
    session: Pick<PostgresqlSession, "query">,
    population: RecoveryCandidatePopulation,
    limit: number,
  ): Promise<RecoveryCandidatePage> {
    validateBoundedInteger(limit, "candidateLimit", recoveryBounds.candidateCount);
    const { family, keyColumns, itemKey = onlyColumnKey(keyColumns) } = population;
    const place = this.#places.get(family);
    const result = await session.query<CyclicRow>({
      text: pageStatement(population, place !== undefined),
      values: [limit, ...(place ?? [])],
    });
    const last = result.rows.filter((row) => row.wrapped).at(-1) ?? result.rows.at(-1);
    const keys = result.rows.map((row) => detachedKey(itemKey(row)));
    if (last !== undefined) this.#places.set(family, keyColumns.map((column) => last[column]));
    return asPage(keys);
  }

  /** The page of a family with one fixed item, a candidate while `pendingText` selects any row. */
  async singleton(
    session: Pick<PostgresqlSession, "query">,
    itemKey: Uint8Array,
    pendingText: string,
  ): Promise<RecoveryCandidatePage> {
    const result = await session.query({ text: `SELECT 1 AS pending WHERE EXISTS (${pendingText})` });
    return asPage(result.rows.length === 0 ? [] : [detachedKey(itemKey)]);
  }
}

/** The page of a family that has no population at all for the moment. */
export const noRecoveryCandidates: RecoveryCandidatePage = asPage([]);

type CyclicRow = PostgresqlRow & Readonly<{ wrapped: boolean }>;

/** Both halves stop at the limit by themselves, so an index on the key spares reading the population. */
function pageStatement({ text, keyColumns }: RecoveryCandidatePopulation, continued: boolean): string {
  const columns = keyColumns.join(", ");
  if (!continued) {
    return `SELECT ${columns}, false AS wrapped FROM (${text}) AS population ORDER BY ${columns} LIMIT $1`;
  }
  const place = keyColumns.map((_column, index) => `$${index + 2}`).join(", ");
  return `
    WITH population AS NOT MATERIALIZED (${text}),
    ahead AS (
      SELECT ${columns}, false AS wrapped FROM population
      WHERE (${columns}) > (${place}) ORDER BY ${columns} LIMIT $1
    ),
    behind AS (
      SELECT ${columns}, true AS wrapped FROM population
      WHERE (${columns}) <= (${place}) ORDER BY ${columns} LIMIT $1
    ),
    page AS (
      SELECT ${columns}, wrapped
      FROM (SELECT * FROM ahead UNION ALL SELECT * FROM behind) AS cycle
      ORDER BY wrapped, ${columns} LIMIT $1
    )
    SELECT ${columns}, wrapped FROM page ORDER BY ${columns}
  `;
}

function onlyColumnKey(keyColumns: readonly [string, ...string[]]): (row: PostgresqlRow) => Uint8Array {
  const [column, ...others] = keyColumns;
  if (others.length > 0) throw new TypeError("a recovery population with several key columns must encode its item key");
  return (row) => row[column] as Uint8Array;
}

function detachedKey(value: unknown): Uint8Array {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError("a recovery candidate key must be nonempty bytes");
  }
  return Uint8Array.from(value);
}

/** The only place that makes a page. */
function asPage(keys: readonly Uint8Array[]): RecoveryCandidatePage {
  return keys as RecoveryCandidatePage;
}
