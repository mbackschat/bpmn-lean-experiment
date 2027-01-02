import type {
  PostgresqlRow,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import { recoveryBounds } from "./recovery-contracts.js";
import type { RecoveryCandidatePage } from "./recovery-contracts.js";
import { validateBoundedInteger } from "./recovery-values.js";
import { isUnrecoverableKey, unrecoverableKey } from "./unrecoverable-key.js";

/** What identifies one member, never null, in the order the pages follow, as SQL and as values. */
export type RecoveryCandidateKey = Readonly<{
  /** The key's columns, listed as a SELECT lists them. */
  columns: string;
  /** As many parameters, from `$2` on, since `$1` is the page's limit. */
  place: string;
  /** The key's values in a row. */
  of: (row: PostgresqlRow) => readonly unknown[];
}>;

/** The key that is one column alone. */
export function columnKey(column: string): RecoveryCandidateKey {
  return { columns: column, place: "$2", of: (row) => [row[column]] };
}

/** Everything one family could recover now, described without an order or a limit. */
export type RecoveryCandidatePopulation = Readonly<{
  family: string;
  /** A SELECT without parameters that returns at least the key columns. */
  text: string;
  key: RecoveryCandidateKey;
  /**
   * A column that is true for a member while others, which are not in the population yet, join it once one like this member is settled. A loop that
   * shares its places then asks for the next page as soon as it has an answer and not only after its pause.
   */
  holdsBack?: string;
  /** The lease key of one member; by default the bytes of its key, which is then one column. */
  itemKey?: (row: PostgresqlRow) => Uint8Array;
}>;

/**
 * Makes every candidate page of the recovery families, each family's walking its population in a cycle.
 *
 * A page continues after the last member of the family's previous page and wraps at the end, because a
 * member may stay a candidate for good, as an open instance or a permanently failed item does, and a
 * page that always began at the lowest key would never reach those behind it. The place lives with
 * this pager, so its owner keeps one for as long as it polls, and a restarted worker begins again at
 * the lowest key. A page is returned in key order, holds each member once, and has detached keys. A member whose key
 * names no lease is in it under an `unrecoverableKey`, so that it holds up no other.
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
    const { family, key, holdsBack, itemKey = onlyColumn(key) } = population;
    const place = this.#places.get(family);
    const result = await session.query<CyclicRow>({
      text: pageStatement(population, place !== undefined),
      values: [limit, ...(place ?? [])],
    });
    const last = result.rows.filter((row) => row.wrapped).at(-1) ?? result.rows.at(-1);
    if (last !== undefined) this.#places.set(family, key.of(last));
    return asPage(result.rows.map((row) => leaseKey(row, key, itemKey)), holdsBack !== undefined && result.rows.some((row) => Boolean(row[holdsBack])));
  }

  /**
   * The wanted ones among the next `limit` members, for a population of which hardly one is wanted while no index tells which. To find none,
   * `page` looks at all of them at every call; here a call looks at `limit` of them, and a wanted one is found as the turn comes to it.
   * `wanted` is a condition over the row `member` of `text`, and an index has to have the members in the order of the key.
   */
  async walk(
    session: Pick<PostgresqlSession, "query">,
    population: RecoveryCandidatePopulation,
    wanted: string,
    limit: number,
  ): Promise<RecoveryCandidatePage> {
    validateBoundedInteger(limit, "candidateLimit", recoveryBounds.candidateCount);
    const { family, text, key, itemKey = onlyColumn(key) } = population;
    const place = this.#places.get(family);
    const { rows } = await session.query<WalkedRow>({
      text: `
        SELECT * FROM (
          SELECT member.*, (${wanted}) IS TRUE AS is_wanted, row_number() OVER (ORDER BY ${key.columns}) AS nth, count(*) OVER () AS members
          FROM (
            SELECT * FROM (${text}) AS population ${place === undefined ? "" : `WHERE (${key.columns}) > (${key.place})`} ORDER BY ${key.columns} LIMIT $1
          ) AS member
        ) AS looked_at
        WHERE is_wanted OR nth = members ORDER BY nth
      `,
      values: [limit, ...(place ?? [])],
    });
    const last = rows.at(-1);
    if (last !== undefined && Number(last.members) === limit) this.#places.set(family, key.of(last));
    else this.#places.delete(family);
    return asPage(rows.filter((row) => row.is_wanted).map((row) => leaseKey(row, key, itemKey)));
  }

  /**
   * The members that `text` selects, in its order and always from its beginning, for the lists of
   * `RecoveryShares` that get a share of the claims only, so that they keep no other member from its turn. `text` has the limit `$1`.
   */
  async inOrder(
    session: Pick<PostgresqlSession, "query">,
    members: Omit<RecoveryCandidatePopulation, "family">,
    limit: number,
  ): Promise<RecoveryCandidatePage> {
    validateBoundedInteger(limit, "candidateLimit", recoveryBounds.candidateCount);
    const { text, key, itemKey = onlyColumn(key) } = members;
    const result = await session.query({ text, values: [limit] });
    return asPage(result.rows.map((row) => leaseKey(row, key, itemKey)));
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

  /** The same of a family with two fixed items. */
  async two(
    session: Pick<PostgresqlSession, "query">,
    [[firstKey, firstText], [secondKey, secondText]]: readonly [readonly [Uint8Array, string], readonly [Uint8Array, string]],
  ): Promise<RecoveryCandidatePage> {
    const { rows: [row] } = await session.query({ text: `SELECT CASE WHEN EXISTS (${firstText}) THEN 1 ELSE 0 END AS first, CASE WHEN EXISTS (${secondText}) THEN 1 ELSE 0 END AS second` });
    return asPage([...Number(row?.first) === 1 ? [detachedKey(firstKey)] : [], ...Number(row?.second) === 1 ? [detachedKey(secondKey)] : []]);
  }
}

/** The page of a family that has no population at all for the moment. */
export const noRecoveryCandidates: RecoveryCandidatePage = asPage([]);

type CyclicRow = PostgresqlRow & Readonly<{ wrapped: boolean }>;
/** The last member stands in the answer for its place, also where nobody wants it. `members` is how many were looked at. */
type WalkedRow = PostgresqlRow & Readonly<{ is_wanted: boolean; members: unknown }>;

/** Both halves stop at the limit by themselves, so an index on the key spares reading the population. */
function pageStatement({ text, key: { columns, place }, holdsBack }: RecoveryCandidatePopulation, continued: boolean): string {
  const taken = holdsBack === undefined ? columns : `${columns}, ${holdsBack}`;
  if (!continued) {
    return `SELECT ${taken}, false AS wrapped FROM (${text}) AS population ORDER BY ${columns} LIMIT $1`;
  }
  return `
    WITH population AS NOT MATERIALIZED (${text}),
    ahead AS (
      SELECT ${taken}, false AS wrapped FROM population
      WHERE (${columns}) > (${place}) ORDER BY ${columns} LIMIT $1
    ),
    behind AS (
      SELECT ${taken}, true AS wrapped FROM population
      WHERE (${columns}) <= (${place}) ORDER BY ${columns} LIMIT $1
    ),
    page AS (
      SELECT ${taken}, wrapped
      FROM (SELECT * FROM ahead UNION ALL SELECT * FROM behind) AS cycle
      ORDER BY wrapped, ${columns} LIMIT $1
    )
    SELECT ${taken}, wrapped FROM page ORDER BY ${columns}
  `;
}

function leaseKey(row: PostgresqlRow, key: RecoveryCandidateKey, itemKey: (row: PostgresqlRow) => unknown): Uint8Array {
  try {
    const made = detachedKey(itemKey(row));
    // A stored key may be any bytes, and one taken as it is could be the key made for another row.
    if (made.byteLength <= recoveryBounds.itemKeyBytes && !isUnrecoverableKey(made)) return made;
  } catch {
    // The row itself is at fault: its family's other members have keys.
  }
  return unrecoverableKey(key.of(row));
}

function onlyColumn(key: RecoveryCandidateKey): (row: PostgresqlRow) => unknown {
  if (key.columns.includes(",")) {
    throw new TypeError("a recovery population with several key columns must encode its item key");
  }
  return (row) => key.of(row)[0];
}

function detachedKey(value: unknown): Uint8Array {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError("a recovery candidate key must be nonempty bytes");
  }
  return Uint8Array.from(value);
}

/** The only place that makes a page. */
function asPage(keys: readonly Uint8Array[], holdsBack = false): RecoveryCandidatePage {
  return (holdsBack ? Object.assign(keys, { holdsBack }) : keys) as RecoveryCandidatePage;
}
