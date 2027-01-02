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

/** What a statement read `after` beyond half as much again and 20 pages more than `before` for the nearest number of items, `null` where that is nothing. */
export function grownPages(before: PagesRead, after: PagesRead): Readonly<{ items: number; pages: number; earlier: readonly [items: number, pages: number] | null }> | null {
  for (const [items, pages] of after) {
    const [earlier] = [...before].toSorted(([left], [right]) => Math.abs(left - items) - Math.abs(right - items));
    if (pages > (earlier?.[1] ?? 0) * 1.5 + 20) return { items, pages, earlier: earlier ?? null };
  }
  return null;
}
