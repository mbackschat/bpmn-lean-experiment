/** Whether a statement reads more once there is more stored, told apart from one that is only given more to look up. */
import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";

/** The most pages that one statement read, by how many items it was given. */
export type PagesRead = ReadonlyMap<number, number>;

/** The length of the longest list among the values, 0 without one. */
export const itemsGiven = ({ values = [] }: PostgresqlQuery): number => Math.max(0, ...values.map((value) => Array.isArray(value) ? value.length : 0));

/**
 * The statement with the most items that it was given `earlier` too, but one at least. How many a Worker finds due at one look follows how fast it runs
 * and not what is stored, so the pages for more of them tell nothing, while four times as many could hide that it goes through a table.
 */
export function withItemsOf(query: PostgresqlQuery, earlier: PagesRead | undefined): PostgresqlQuery {
  const given = itemsGiven(query);
  const before = [...earlier?.keys() ?? []].filter((items) => items <= given);
  if (given === 0 || before.length === 0) return query;
  const items = Math.max(1, ...before);
  return { ...query, values: query.values!.map((value: unknown) => Array.isArray(value) && value.length === given ? value.slice(0, items) : value) };
}

/** What is measured of a statement: with the items it was given and with a single one the first time, and with as many as `earlier` from then on. */
export function toMeasure(query: PostgresqlQuery, earlier: PagesRead | undefined): readonly PostgresqlQuery[] {
  if (earlier !== undefined) return [withItemsOf(query, earlier)];
  // Zero as the number of an earlier time leaves one item.
  return itemsGiven(query) > 1 ? [query, withItemsOf(query, new Map([[0, 0]]))] : [query];
}

/**
 * What a statement read `after` beyond what it may, `null` where that is nothing. It may read half as much again and 20 pages more than `before` for the
 * largest number of items that is not above its own. Where it was only given more items before, it may read no more than for the fewest of those: half as
 * much again as for a thousand could hide that it goes through a table for three. What it read for no items counts only where nothing else is known.
 */
export function grownPages(before: PagesRead, after: PagesRead): Readonly<{ items: number; pages: number; earlier: readonly [items: number, pages: number] | null }> | null {
  const sorted = [...before].toSorted(([left], [right]) => left - right);
  for (const [items, pages] of after) {
    const fewer = sorted.findLast(([earlier]) => earlier <= items && (earlier > 0 || items === 0));
    const more = sorted.find(([earlier]) => earlier > items);
    const earlier = fewer ?? more ?? sorted[0] ?? null;
    if (pages > (earlier !== null && earlier[0] > items ? earlier[1] : (earlier?.[1] ?? 0) * 1.5 + 20)) return { items, pages, earlier };
  }
  return null;
}
