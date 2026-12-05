/**
 * The operation count of the cost-witness build (`cost-witness.test.ts`): what the counting `map.js` substitute
 * (`cost-witness-map.ts`) adds up, and the probe program reads, in the one process that loads both.
 */

/** The three kinds of work an ordered-map operation does that grows with the map: see `cost-witness-map.ts`. */
export type Count = { comparisons: number; callbacks: number; materialized: number };

const book: Count = { comparisons: 0, callbacks: 0, materialized: 0 };
let active = false;

/** Whether the wrappers count: only between `restart` and `counted`, so the setup runs at the kernel's own speed. */
export const isCounting = (): boolean => active;

export const addComparisons = (n: number): void => { book.comparisons += n; };
export const addCallbacks = (n: number): void => { book.callbacks += n; };
export const addMaterialized = (n: number): void => { book.materialized += n; };

/** The count since the last `restart`, as a copy; counting stops. */
export function counted(): Count {
  active = false;
  return { ...book };
}

/** Start counting afresh: only what follows is counted. */
export function restart(): void {
  book.comparisons = book.callbacks = book.materialized = 0;
  active = true;
}

/** The measure of a count: every comparator call, traversal callback and map entry materialized whole, each one operation. */
export const operations = (count: Count): number => count.comparisons + count.callbacks + count.materialized;
